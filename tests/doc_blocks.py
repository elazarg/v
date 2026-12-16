#!/usr/bin/env -S python3 -B
"""Compile every V fence in the user documentation, including fragments."""

from functools import cache
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory
from urllib.parse import unquote, urlsplit

from pipe import invoke_pipe, meter_fields
from shortlist import LIBRARY, ROOT, invoke, require


FENCE = re.compile(r'^[ \t]*```v[ \t]*\n(.*?)^[ \t]*```[ \t]*$', re.M | re.S)
TOKEN = re.compile(r'//[^\n]*|"[^"]*"|\w+|\S')


def tokens(code):
    return [m for m in TOKEN.finditer(code) if not m.group().startswith('//')]


def embed(code, source):
    """Splice the actual prose excerpt into its executable context.

    Ignore comments and spacing for locating the region only. For the
    two elided else arms, restore the body up to its matching brace.
    """
    excerpt = [t.group() for t in tokens(code)]
    positions = tokens(source)
    words = [t.group() for t in positions]
    before = excerpt[:excerpt.index('…')] if '…' in excerpt else excerpt
    for i, token in enumerate(words):
        end = i + len(before)
        if token != before[0] or words[i:end] != before:
            continue
        if '…' in excerpt:
            require(before[-1] == '{', code)
            depth = 1
            start = end
            while depth and end < len(words):
                depth += (words[end] == '{') - (words[end] == '}')
                end += 1
            after = excerpt[len(before) + 1:]
            if depth or words[end - 1:end - 1 + len(after)] != after:
                continue
            code = code.replace('…', source[positions[start].start():positions[end - 1].start()])
            end += len(after) - 1
        return source[:positions[i].start()] + '\n' + code + '\n' + source[positions[end - 1].end():]
    return None


def context(code, examples):
    # These fragments illustrate rules without repeating declarations.
    if code.startswith('on Full grant'):
        return 'library', '.vlib', '''
          exits Response { Ready(array); Full(array); }
          own fn request(array, word width) returns Response prove {
            grant <= capacity + width + 10, extra_cells <= 2*capacity + width, frames <= 1;
        ''' + code + '''
          } {
            if width == 0 { wrap Response.Ready; } else {
              reserve width;
              match { ready { cancel; wrap Response.Ready; } refused { wrap Response.Full; } }
            }
          }'''
    if code.startswith('prove') and 'when count == 2' in code:
        example = (LIBRARY / 'forecast.vlib').read_text()
        return 'library', '.vlib', example.replace('returns Forecast {', 'returns Forecast\n' + code + '{')
    for path, source in examples:
        complete = embed(code, source)
        if complete is not None:
            return path.parent.name, path.suffix, complete

    extra = ''
    if code.startswith('own fn expand('):
        extra = 'fn firstValue(mut array data) returns word steps infer { for x in data { return x; } return 0; }'
    elif code.startswith('own fn tryReading('):
        extra = (LIBRARY / 'ingest.vlib').read_text().split('own fn tryReading(')[0]
    elif code.startswith('own fn prepare('):
        extra = 'use "booking.vlib"; exits Room { Reserved(array); Full(array); }'
    elif code.startswith('own fn recordAttempt('):
        extra = 'use "telemetry.vlib";'
    elif code.startswith('contract fn smallest('):
        extra = 'use "heap.vlib";'
    elif code.startswith('word clipped'):
        code = 'own fn lengths(array, word limit) returns array {\n' + code + '}'
    elif code.startswith('borrow first.readAt('):
        extra = '''fn readAt(mut array a, word pos) returns word steps infer {
          let x = 0;
          if index i = pos in a { load a[i] into x; }
          return x;
        }'''
        code = 'own fn fetch(array, array, word limit) returns (array, array) {\n' + code + '}'
    elif code.startswith('repeat len(samples)'):
        code = '''fn sumThirds(mut array samples, word pos) returns word steps infer {
          let item = 0; let sum = 0;
        ''' + code + 'return sum; }'
    if code.startswith('pool '):
        return ('root' if '"examples/' in code else 'library'), '.v', code
    return 'library', '.vlib', extra + '\n' + code


# The guides use inline relative links and Markdown headings. Check the
# fragment too, so a section renamed or demoted to bold text breaks CI.
LINK = re.compile(r'\[[^\]\n]*\]\(([^)\s]+)\)')


@cache
def anchors(path):
    seen = set()
    text = re.sub(r'^```.*?^```[ \t]*$', '', path.read_text(), flags=re.M | re.S)
    for heading in re.findall(r'^#+[ \t]+(.+?)\s*$', text, re.M):
        title = re.sub(r'\[([^]]+)\]\([^)]+\)', r'\1', heading)
        slug = re.sub(r'[^\w\s-]', '', title.lower()).replace(' ', '-')
        anchor, i = slug, 0
        while anchor in seen:
            i += 1
            anchor = f'{slug}-{i}'
        seen.add(anchor)
    return seen


def check_links(docs):
    count = 0
    for doc in docs:
        for raw in LINK.findall(doc.read_text()):
            url = urlsplit(raw)
            if url.scheme or url.netloc:
                continue
            target = (doc.parent / unquote(url.path)).resolve() if url.path else doc
            location = f'{doc.relative_to(ROOT)} links to {raw}'
            require(target.is_relative_to(ROOT) and target.exists(), location)
            if target.suffix == '.md' and url.fragment:
                require(unquote(url.fragment) in anchors(target), location)
            count += 1
    print(f'Checked {count} relative documentation links.')


def check_docs(cli, tmp):
    examples = []
    for folder in (LIBRARY, ROOT / 'examples/io'):
        copy = tmp / 'examples' / folder.name
        copy.mkdir(parents=True)
        for path in sorted(folder.iterdir()):
            if path.suffix in ('.v', '.vlib'):
                examples.append((path, path.read_text()))
            if path.suffix == '.vlib':
                shutil.copy(path, copy)
    count = 0
    docs = [ROOT / 'README.md', *sorted((ROOT / 'docs').rglob('*.md')),
            *sorted((ROOT / 'examples').rglob('*.md'))]
    check_links([*docs, *sorted((ROOT / 'experimental').rglob('*.md')),
                 *sorted((ROOT / 'trials').rglob('*.md'))])
    for doc in docs:
        text = doc.read_text()
        for match in FENCE.finditer(text):
            location = f"{doc.relative_to(ROOT)} line {text.count(chr(10), 0, match.start()) + 1}"
            block = match[1].strip() + '\n'
            require(tokens(block), f'empty V excerpt at {location}')
            where, suffix, code = context(block, examples)
            base = tmp if where == 'root' else tmp / 'examples' / where
            path = base / ('excerpt' + suffix)
            path.write_text(code)
            try:
                if doc.name == 'ProjectReview.md' and 'f(absent)' in block:
                    message = invoke(cli, 'check', path, accept=False)
                    require('free steps' in message and 'absent' not in message, message)
                elif doc.name == 'ProjectReview.md' and 'own fn bad(' in block:
                    result = invoke_pipe(cli, b'a', service=path, name='bad', width=1,
                                         steps=100, frames=5, meter=True)
                    require(result.returncode and b'changed buffer shape' in result.stderr, result)
                    meter_fields(result, attempts=1, read=1, spent=7, held=0, written=0)
                else:
                    invoke(cli, 'trace' if suffix == '.v' else 'check', path)
            except ValueError as error:
                raise ValueError(f'{location} ({block.splitlines()[0]})\n{error}') from error
            count += 1
    require(count, 'no V snippets found')
    print(f'Checked {count} V excerpts in the README, guides and examples.')


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        check_docs(sys.argv[1], Path(directory))
