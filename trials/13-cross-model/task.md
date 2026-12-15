# Scatter-gather descriptor table shaping

Drivers often hand a DMA engine a table of `(address, length)` descriptors. Hardware usually limits how long one descriptor may be and which address boundaries it may cross. This library has two operations on the same table:

- `opA(table, x, y)` **splits** descriptors so that they obey the limits.
- `opB(table, x, y)` **coalesces** neighbouring descriptors where the limits allow it.

Both work in place on a mutable list of unsigned 32-bit words and return one unsigned 32-bit word. All word values, parameter values and list lengths from 0 to 2^32−1 are valid inputs.

## Table layout

- The list is a sequence of 2-word slots. Slot `i` is word `2i` (**start address**) and word `2i+1` (**length word**).
- The **capacity** is `floor(length / 2)` slots. If the list length is odd, the last word is not part of any slot and is never changed.
- In a length word:
  - the **byte count** is the value modulo 2^31;
  - the **end-of-packet flag (EOP)** is set when the value is at least 2^31.
- The **live list** starts at slot 0 and stops before the first slot whose byte count is 0. Both `0x00000000` and `0x80000000` stop it, whatever the address word holds. If there is no such slot, the live list fills the whole capacity. Slots after the stopping slot are not descriptors, even if they look like them.

A live descriptor covers addresses `start` up to, but not including, `start + count`, computed as exact integers.

- It is **valid** if `start + count ≤ 2^32`. A descriptor may end exactly at the top of the address space.
- Otherwise it is **malformed** (it would wrap around). It stays in the list, but it is never split and never merged with either neighbour.

## Parameters (same meaning for both operations)

- **x, the boundary.** If `x > 0`, a produced descriptor must not contain addresses on both sides of an absolute multiple of `x`. A descriptor may end exactly at a multiple, or start at one. `x` need not be a power of two. `x = 0` means no boundary.
- **y, the maximum byte count.** If `1 ≤ y ≤ 2^31−1`, that is the limit. If `y = 0` or `y ≥ 2^31`, the limit is `2^31−1`.

## opA: split

Each valid descriptor is replaced, in order, by consecutive pieces covering exactly the same addresses. Starting at its start address, each piece is as long as possible without exceeding the maximum or crossing a boundary. If the original had EOP set, **only its last piece** has EOP. Malformed descriptors are copied unchanged. Neighbouring descriptors are never combined.

- **If the resulting list exceeds the capacity:** return `0xFFFFFFFF` and change nothing.
- **Otherwise:** return the number of descriptors in the resulting list.
  - The result occupies slots from 0 onward.
  - If the number of descriptors increased and the result is shorter than the capacity, both words of the slot just after it are set to 0.
  - All other words keep their previous values. If the number did not increase, nothing changes.

## opB: coalesce

Process the live list from left to right, keeping one current output descriptor. The next input descriptor is absorbed into it only if **all** of these hold:

1. both are valid;
2. the current descriptor does not have EOP set;
3. the next start equals the current start plus the current count exactly (address 0 does **not** follow an address range ending at 2^32);
4. the combined count does not exceed the maximum;
5. the combined range does not cross a boundary.

An absorbed descriptor adds its count, and the combined descriptor takes its EOP flag. If it cannot be absorbed, it becomes the new current output descriptor, unchanged. Descriptors are only joined whole: they are never split, reordered or partly moved. A descriptor that already breaks the limits is therefore left as it is.

The result occupies slots from 0 onward. Every slot vacated by the shortening (from the new count up to the old count) has both words set to 0. All other words are unchanged. The return value is the new number of descriptors.

## Examples

**1. Split with boundary `x = 0x1000` and maximum `y = 0x18`** (capacity 4, one live descriptor, old data in the last slot):

    before: [0x0FF0, 0x80000030,  0, 0,  0, 0,  0x1234, 0x5678]
    opA returns 3
    after:  [0x0FF0, 0x10,  0x1000, 0x18,  0x1018, 0x80000008,  0, 0]

**2. Then `opB` on that result, with `x = 0x1000`, `y = 0`:**

    opB returns 2
    after:  [0x0FF0, 0x10,  0x1000, 0x80000020,  0, 0,  0, 0]

With `x = 0` instead, it would return 1 and leave `[0x0FF0, 0x80000030, 0,0, 0,0, 0,0]`.

**3. Split that does not fit** (`x = 10`, `y = 0`; four descriptors needed, capacity 2):

    before: [0, 30,  100, 5,  9]
    opA returns 0xFFFFFFFF, list unchanged

**4. Coalesce with EOP and an early stop** (`x = 0`, `y = 0`):

    before: [0, 4,  4, 0x80000004,  8, 4,  12, 4,  77, 0x80000000,  16, 4]
    opB returns 2
    after:  [0, 0x80000008,  8, 8,  0, 0,  0, 0,  77, 0x80000000,  16, 4]

**5. No wrap-around joining:** `opB([0xFFFFFFF0, 0x10, 0, 0x10], 0, 0)` returns 2 and changes nothing.

**6. Malformed descriptor:** `opA([0xFFFFFFF0, 0x20, 0, 0], 8, 0)` returns 1 and changes nothing.

**7. Too short to hold a slot:** for `[]` or `[5]`, both operations return 0 and change nothing.
