; SPDX-License-Identifier: Zlib OR Apache-2.0 WITH LLVM-exception OR MIT
    .area   _CODE
    .globl  ___floatsihf
    .globl  ___floatunsihf

;===------------------------------------------------------------------------===;
;@ _Float16 __floatsihf(int32_t a)
;@     ensures
;@         same(result, (_Float16)a);
;@     tests
;@         exhaustive;
;===------------------------------------------------------------------------===;
___floatsihf:
    bit     7, h
    jr      z, ___floatunsihf
    xor     a
    sub     e
    ld      e, a
    ld      a, #0
    sbc     a, d
    ld      d, a
    ; The high half only has to be 0 or not: it is 0 if HL = 0xFFFF and DE
    ; was not 0.
    jr      nc, __sihf_negated
    inc     hl
__sihf_negated:
    call    ___floatunsihf
    set     7, d
    ret

;===------------------------------------------------------------------------===;
;@ _Float16 __floatunsihf(uint32_t a)
;@     ensures
;@         same(result, (_Float16)a);
;@     tests
;@         prove unroll 9;
;===------------------------------------------------------------------------===;
___floatunsihf:
    ld      a, h
    or      l
    jr      nz, __sihf_infinity
    ex      de, hl
    or      h
    ld      a, #31
    jr      nz, __sihf_bit
    ld      a, l
    or      a
    ret     z
    ld      h, l            ; below 256: shift a byte at once
    ld      l, d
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
    ld      d, a
    ld      e, h
    ; Round up if L is above 0x80, or is 0x80 and E is odd.
    ld      a, h
    rra
    ld      a, l
    adc     a, #0x7F
    ret     nc
    inc     de
    ret
__sihf_infinity:
    ld      de, #0x7C00
    ret
