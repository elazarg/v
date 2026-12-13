# Bounded selection and merge

Implement three array operations from Python 3.14.4's standard-library `heapq`, restricted to unsigned words and with no key functions. Also implement the two client entry points below using those library operations.

A word ranges from 0 through 4,294,967,295. Comparisons interpret words as unsigned. All arguments and results are words or arrays of words. Arrays are read-only input, and all result arrays retain duplicates. Array lengths and the combined lengths of inputs to a two-array operation fit in a word. Empty input arrays and selection counts of zero are valid.

## Library

- `nsmallest(k, values)` returns the first `min(k, len(values))` elements of the ascending ordering of `values`. Example: `nsmallest(3, [8, 2, 4, 2]) = [2, 2, 4]`.
- `nlargest(k, values)` returns the first `min(k, len(values))` elements of the descending ordering of `values`. Example: `nlargest(3, [8, 2, 8, 4]) = [8, 8, 4]`.
- `merge(left, right)` takes two arrays sorted in nondecreasing order and returns their combined elements in nondecreasing order. Example: `merge([0, 3, 3], [1, 3, 8]) = [0, 1, 3, 3, 3, 8]`.

For either selector, let `n` be the input length and `r = min(k, n)`. Worst-case time must be `O(1 + n log(1 + r))` and additional live storage must be `O(1 + r)`. For merge with lengths `n` and `m`, worst-case time must be `O(1 + n + m)` and additional live storage must be `O(1)`. Additional storage excludes input arrays and the storage into which the operation writes its final result, and includes temporary arrays and call frames. The bounds count word-level operations and words of storage.

## Clients

- `cheapest_quotes(k, first, second)` accepts two unordered arrays of quotes from separate sources. Use `nsmallest` to take up to `k` quotes from each source, then use `merge` on those shortlists. Return the first `min(k, len(first) + len(second))` quotes from the merged result. Example: `cheapest_quotes(3, [11, 2], [9, 2, 5]) = [2, 2, 5]`. For input lengths `n` and `m`, let `r = min(k, n + m)`. Worst-case time must be `O(1 + (n + m) log(1 + r))` and additional live storage must be `O(1 + r)`, counting the shortlists and merged intermediate.
- `highest_readings(k, readings)` accepts an unordered array of sensor readings. Use `nlargest` to return the highest `min(k, len(readings))` readings in descending order. Example: `highest_readings(2, [0, 2147483648, 4294967295, 1]) = [4294967295, 2147483648]`. This entry point has the same time and storage bounds as `nlargest`.
