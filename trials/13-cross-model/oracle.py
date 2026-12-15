_E = 1 << 31
_SPACE = 1 << 32
_FAIL = _SPACE - 1


def _live(a, zero_word_term=False):
    cap = len(a) // 2
    n = 0
    while n < cap:
        w = a[2 * n + 1]
        if (w == 0) if zero_word_term else (w % _E == 0):
            break
        n += 1
    return n


def _limit(y, raw_limit=False):
    if raw_limit:
        return y if y else _E - 1
    return y if 0 < y < _E else _E - 1


def _split(a, x, y, eop_all=False, relative=False, partial=False,
           no_term=False, zero_word_term=False, split_bad=False,
           raw_limit=False):
    cap = len(a) // 2
    n = _live(a, zero_word_term)
    limit = _limit(y, raw_limit)
    out = []

    def overflow():
        if partial:
            for i in range(cap):
                a[2 * i], a[2 * i + 1] = out[i]
        return _FAIL

    for i in range(n):
        s, w = a[2 * i], a[2 * i + 1]
        c, eop = w % _E, w // _E
        if c == 0 or (s + c > _SPACE and not split_bad):
            out.append((s, w))
            if len(out) > cap:
                return overflow()
            continue
        while c:
            p = min(c, limit)
            if x:
                p = min(p, x if relative else x - s % x)
            c -= p
            flag = eop * _E if (c == 0 or eop_all) else 0
            out.append((s % _SPACE, (p + flag) % _SPACE))
            if len(out) > cap:
                return overflow()
            s += p

    k = len(out)
    if k > n:
        for i in range(k):
            a[2 * i], a[2 * i + 1] = out[i]
        if k < cap and not no_term:
            a[2 * k] = 0
            a[2 * k + 1] = 0
    return k


def _merge(a, x, y, ignore_eop=False, wrap=False, stale=False,
           inclusive=False, zero_word_term=False, raw_limit=False):
    n = _live(a, zero_word_term)
    limit = _limit(y, raw_limit)
    out = []
    for i in range(n):
        s, w = a[2 * i], a[2 * i + 1]
        c = w % _E
        if out:
            ps, pw = out[-1]
            pc = pw % _E
            end = ps + pc
            if wrap:
                end %= _SPACE
            last = s + c if inclusive else s + c - 1
            if ((ignore_eop or pw < _E)
                    and end == s
                    and s + c <= _SPACE
                    and pc + c <= limit
                    and (x == 0 or ps // x == last // x)):
                out[-1] = (ps, (pc + c + (w // _E) * _E) % _SPACE)
                continue
        out.append((s, w))

    k = len(out)
    for i in range(k):
        a[2 * i], a[2 * i + 1] = out[i]
    if not stale:
        for i in range(2 * k, 2 * n):
            a[i] = 0
    return k


def opA(a, x, y):
    return _split(a, x, y)


def opB(a, x, y):
    return _merge(a, x, y)


def _mutant(split_opts, merge_opts):
    def run(which, a, x, y):
        if which == 'opA':
            return _split(a, x, y, **split_opts)
        return _merge(a, x, y, **merge_opts)
    return run


MUTANTS = {
    'eop_on_every_piece': _mutant({'eop_all': True}, {}),
    'merge_crosses_end_of_packet': _mutant({}, {'ignore_eop': True}),
    'boundary_relative_to_start': _mutant({'relative': True}, {}),
    'contiguity_wraps_address_space': _mutant({}, {'wrap': True}),
    'partial_write_on_overflow': _mutant({'partial': True}, {}),
    'growth_without_terminator': _mutant({'no_term': True}, {}),
    'vacated_slots_left_stale': _mutant({}, {'stale': True}),
    'flag_only_word_is_live': _mutant({'zero_word_term': True},
                                      {'zero_word_term': True}),
    'large_limit_not_clamped': _mutant({'raw_limit': True},
                                       {'raw_limit': True}),
    'malformed_descriptor_split': _mutant({'split_bad': True}, {}),
    'merge_ending_on_boundary_refused': _mutant({}, {'inclusive': True}),
}


def cases():
    E = _E
    M = _FAIL

    def z(slots):
        return [0, 0] * slots

    # degenerate sizes and terminators
    yield [], 0, 0, 0, 0
    yield [5], 4, 4, 4, 4
    yield [100, 0], 4, 1, 0, 0
    yield [100, E, 7, 7], 2, 0, 0, 0
    yield [0, 4, 4, E, 8, 4], 2, 0, 0, 0
    yield [0, 4, 0, 0, 4, 4], 0, 0, 0, 0
    # split then rejoin
    yield [0x1000, 0x30] + z(3), 0x10, 0, 0, 0
    yield [0x0FF0, E + 0x30] + z(2) + [0x1234, 0x5678], 0x1000, 0x18, 0x1000, 0
    yield [0x0FF0, E + 0x20] + z(3), 0x1000, 0, 0, 0
    yield [10, 25] + z(3), 0, 10, 0, 20
    yield [6, E + 30] + z(8), 16, 7, 16, 0
    # capacity edges
    yield [0, 100, 200, 4, 0, 0], 10, 0, 0, 0
    yield [0, 30] + z(2), 10, 0, 0, 0
    yield [0, 31] + z(2), 10, 0, 0, 0
    yield [0, E + 0x7FFFFFFF, 0, 0], 1, 1, 0, 0
    yield [0, 4, 4, E + 4, 16, 64, 0, 0, 9], 8, 0, 0, 0
    yield [8, 8, 0, 0, 99, 99, 77, 77], 4, 0, 0, 4
    yield [0, 4, 4, 4, 8, 4], 0, 0, 0, 0
    yield [0, 4, 4, 4, 12345], 2, 0, 0, 0
    yield [0, 8, 8, 8, 31], 4, 0, 4, 0
    # end of packet
    yield [0, E + 4, 4, 4, 8, E + 4, 12, 4], 0, 0, 0, 0
    yield [0, E + 12] + z(4), 4, 0, 4, 0
    # boundaries and limits while merging
    yield [12, 4, 16, 4, 20, 4, 24, 8], 0, 0, 16, 0
    yield [8, 4, 12, 4], 0, 0, 16, 0
    yield [5, 20] + z(4), 12, 0, 24, 0
    yield [0, 6, 6, 6, 12, 6, 18, 6], 0, 0, 0, 12
    yield [0, 6, 6, 7], 0, 0, 0, 12
    yield [0, 40, 40, 2, 42, 2], 0, 0, 0, 8
    # top of the address space
    yield [0xFFFFFFF0, 0x10, 0, 0x10], 0, 0, 0, 0
    yield [0xFFFFFFF0, E + 0x10] + z(3), 8, 0, 0, 0
    yield [0xFFFFFFF0, 0x20] + z(5), 8, 8, 0, 0
    yield [0xFFFFFFE0, 0x10, 0xFFFFFFF0, 0x20], 0, 0, 0, 0
    yield [0xFFFFFFF0, E + 0x20, 0x10, 4], 0, 0, 0, 0
    yield [0xFFFFFFF0, 0x20, 0x10, 4] + z(2), 0, 4, 0, 0
    yield [0xFFFFFFFE, 2] + z(2), M, 0, M, 0
    # large counts and parameters
    yield [0, 0x60000000, 0x60000000, 0x60000000], 0, 0, 0, M
    yield [0, 0x40000000, 0x40000000, 0x40000000], 0, E, 0, E
    yield [0, 0x40000000, 0x40000000, 0x3FFFFFFF], 0, M, 0, 0
    yield [1, 0x7FFFFFFF] + z(2), E, 0, E, 0
    # tiny limits
    yield [3, 3] + z(3), 1, 0, 0, 0
    yield [3, E + 3] + z(3), 0, 1, 0, 2
    yield [0, 17] + z(7), 0, 5, 8, 0
    # order, gaps and overlaps
    yield [0, 4, 5, 4, 8, 4], 0, 0, 0, 0
    yield [8, 4, 4, 4, 0, 4], 0, 0, 0, 0
    yield [0, 8, 4, 8, 12, 4], 0, 0, 0, 0
    # long chains and several expanding records
    yield [0, 1, 1, 1, 2, 1, 3, 1, 4, 1, 0, 0, 55, 55], 0, 0, 0, 0
    yield [0, 12, 100, E + 12, 200, 12] + z(8), 4, 0, 0, 8
    yield [2, 3, 5, 9, 14, E + 1, 15, 20] + z(10) + [42], 8, 6, 12, 10
    yield [0, 16, 16, 16] + z(2), 8, 0, 4, 0
