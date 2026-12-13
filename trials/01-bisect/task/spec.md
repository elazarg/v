# Sorted-array search and insertion

Implement three operations from CPython 3.14.4's `bisect` module over unsigned 32-bit integers, and use the operations from two clients. The Python standard library for that release is the behavioral reference.

## Representation and domain

A word is an integer in the inclusive range 0 through 4,294,967,295. Compare words by their unsigned values. An array is a finite ordered list of words. Each `sorted_words` argument is nondecreasing and may be empty or contain any number of duplicates. In all accepted calls with a single array, its input length is at most 4,294,967,294. In the batch client, the sum of the input lengths is at most 4,294,967,295. Every result position and count thus fits in a word. External argument validation for inputs outside the domain is outside the specification.

## Library API

| Operation | Arguments | Result |
|---|---|---|
| `bisect_left` | `sorted_words, word` | The number of elements strictly less than `word`. |
| `bisect_right` | `sorted_words, word` | The number of elements less than or equal to `word`. |
| `insort_right` | `sorted_words, word` | The array produced by inserting `word` at its right insertion position, after all existing copies of that value. |

Both searches cover the entire array. The `insort_right` result represents the state of the Python list after the Python routine mutates it. Use the candidate environment's natural representation for returning or updating the array. The observable result consists of the array contents.

## Clients and reuse

1. `closed_interval_count(sorted_words, lower, upper)` returns the number of elements in the inclusive interval from `lower` through `upper`, with `lower <= upper` required. It calls both library searches.
2. `insert_batch(sorted_words, incoming)` returns the final sorted array after inserting the elements of `incoming` in their given order. The incoming array may have any ordering. It calls the shared library insertion operation for each element of the incoming array.

Both clients must exercise the reusable library entry points. An empty incoming array returns the original array contents.

## Resource criteria

Provide verified finite upper bounds for resource use of the library entry points and both clients over their stated domains. State the resource measure and how the bound depends on the input lengths, if it does. Include the resources needed for intermediate arrays and repeated library calls when those contribute to the bounds. No numeric resource ceiling is prescribed.

## Public examples

| Operation | Arguments | Result |
|---|---|---|
| `bisect_left` | `[[0, 2, 2, 4294967295], 2]` | `1` |
| `bisect_right` | `[[0, 2, 2, 4294967295], 2]` | `3` |
| `bisect_right` | `[[], 0]` | `0` |
| `insort_right` | `[[0, 2, 2, 4294967295], 2]` | `[0, 2, 2, 2, 4294967295]` |
| `closed_interval_count` | `[[0, 2, 2, 4294967295], 1, 2]` | `2` |
| `insert_batch` | `[[1, 3], [3, 0, 1]]` | `[0, 1, 1, 3, 3]` |

## Reference case format

The reference generator writes a single JSON array to standard output. Each object has exactly three keys. `operation` names an entry point from the tables, `args` is the ordered list of arguments, and `expected` is the result. Words are JSON integers and arrays are JSON arrays of integers. The two searches and the interval client have word results. The insertion operation and batch client have array results.
