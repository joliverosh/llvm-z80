; SPDX-License-Identifier: Zlib OR Apache-2.0 WITH LLVM-exception OR MIT
    .area   _CODE
    .globl  ___floatsihf
    .globl  ___floatunsihf

;===------------------------------------------------------------------------===;
;@ _Float16 __floatsihf(int32_t a)
;@     ensures
;@         same(result, (_Float16)a);
;@     tests
;@         prove unroll 9;
;===------------------------------------------------------------------------===;
___floatsihf:
    bit     7, d
    jr      z, ___floatunsihf
    xor     a
    sub     c
    ld      c, a
    ld      a, #0
    sbc     a, b
    ld      b, a
    ; The high half only has to be 0 or not: it is 0 if DE = 0xFFFF and BC
    ; was not 0.
    jr      nc, __sihf_negated
    inc     de
__sihf_negated:
    call    ___floatunsihf
    set     7, b
    ret

;===------------------------------------------------------------------------===;
;@ _Float16 __floatunsihf(uint32_t a)
;@     ensures
;@         same(result, (_Float16)a);
;@     tests
;@         prove unroll 9;
;===------------------------------------------------------------------------===;
___floatunsihf:
    ld      a, d
    or      e
    jr      nz, __sihf_infinity
    ld      h, b
    ld      l, c
    or      b
    ld      a, #31
    jr      nz, __sihf_bit
    ld      a, c
    or      a
    ret     z
    ld      h, c            ; below 256: shift a byte at once
    ld      l, b
    ld      a, #23
__sihf_bit:
    ; Shift HL left until its leading 1 falls out.
    dec     a
    add     hl, hl
    jr      nc, __sihf_bit
    ; A:H = exponent and mantissa, L = the bits below
    add     hl, hl
    rla
    add     hl, hl
    rla
    ld      b, a
    ld      c, h
    ; Round up if L is above 0x80, or is 0x80 and C is odd.
    ld      a, h
    rra
    ld      a, l
    adc     a, #0x7F
    ret     nc
    inc     bc
    ret
__sihf_infinity:
    ld      bc, #0x7C00
    ret
