source_filename = "v"

define i32 @kernel(ptr %data, i64 %len, i32 %x, i32 %delta, i32 %fallback) {
  %i = zext i32 %x to i64
  %first = icmp ult i64 %i, %len
  br i1 %first, label %next, label %miss

next:
  %succ = add i32 %x, 1
  %j = zext i32 %succ to i64
  %second = icmp ult i64 %j, %len
  br i1 %second, label %hit, label %miss

hit:
  %src = getelementptr i32, ptr %data, i64 %i
  %dst = getelementptr i32, ptr %data, i64 %j
  %old = load i32, ptr %src, align 4
  %increment = add i32 %old, 1
  store i32 %increment, ptr %dst, align 4
  %again = load i32, ptr %src, align 4
  ret i32 %again

miss:
  ret i32 %fallback
}
