/* QEMU virt board support. All controller policy comes from v_step. */
typedef unsigned int word;
_Static_assert(sizeof(word) == 4, "expected RV32");
extern word v_step(word *state, word *output, word event);
static word state[4], output[WIDTH];
static volatile unsigned char *const uart = (volatile unsigned char *)0x10000000;

static word receive(void) {
    while (!(uart[5] & 1u)) {}
    return uart[0];
}

static void send(word byte) {
    while (!(uart[5] & 32u)) {}
    uart[0] = (unsigned char)byte;
}

static void finish(word status) {
    *(volatile word *)0x100000 = status;
    for (;;) __asm__ volatile ("wfi");
}

#ifdef AUDIT
/* The audit protocol can seed both regions and observe every word. */
extern unsigned char __stack_base[STACK_BYTES];

static word receive32(void) {
    word x = 0;
    for (word i = 0; i < 32; i += 8) x |= receive() << i;
    return x;
}

static void send32(word x) {
    for (word i = 0; i < 32; i += 8) send(x >> i);
}

static inline word retired(void) {
    word n;
    __asm__ volatile ("csrr %0, minstret" : "=r"(n) :: "memory");
    return n;
}

void run(void) {
    send('V');
    for (;;) {
        word op = receive();
        if (op == 2) {
            word untouched = 0;
            while (untouched < sizeof __stack_base && __stack_base[untouched] == 0xa5)
                ++untouched;
            send32(sizeof __stack_base - untouched);
            finish(0x5555);
        }
        if (op > 1) finish(0x13333);
        word event = receive32();
        if (event > 256) finish(0x13333);
        if (op) {
            for (word i = 0; i < 4; ++i) state[i] = receive32();
            for (word i = 0; i < WIDTH; ++i) output[i] = receive32();
        }
        word before = retired();
        word tag = v_step(state, output, event);
        word elapsed = retired() - before;
        send32(tag);
        for (word i = 0; i < 4; ++i) send32(state[i]);
        for (word i = 0; i < WIDTH; ++i) send32(output[i]);
        send32(elapsed);
    }
}
#else
/* Live UART is an open-ended byte stream. It has no EOF event. */
void run(void) {
    for (;;) {
        word tag = v_step(state, output, receive());
        switch (tag) {
        case 0: case 2: break; /* Read, Reject */
        case 1: /* Write */
            if (state[0] > WIDTH) finish(0x13333);
            for (word i = 0; i < state[0]; ++i)
                if (output[i] > 255) finish(0x13333);
            for (word i = 0; i < state[0]; ++i) send(output[i]);
            break;
        case 3: finish(0x5555); /* End */
        default: finish(0x13333);
        }
    }
}
#endif
