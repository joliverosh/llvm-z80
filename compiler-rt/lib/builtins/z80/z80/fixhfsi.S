; SPDX-License-Identifier: Zlib OR Apache-2.0 WITH LLVM-exception OR MIT
    .area   _CODE
    .globl  ___fixhfsi
    .globl  ___fixunshfsi

;===------------------------------------------------------------------------===;
;@ uint32_t __fixunshfsi(_Float16 a)
;@     ensures
;@         a != a || a <= 0 ? result == 0
;@         : a > 65504 ? result == UINT32_MAX
;@         : result == (uint32_t)a;
;@     tests
;@         exhaustive;
;===------------------------------------------------------------------------===;
___fixunshfsi:
    ld      c, #0           ; C = sign and, if signed, exponent
    bit     7, h
    jr      z, __hfsi_convert
__hfsi_zero:
    ld      hl, #0
    ld      d, h
    ld      e, l
    ret

;===------------------------------------------------------------------------===;
;@ int32_t __fixhfsi(_Float16 a)
;@     ensures
;@         a != a ? result == 0
;@         : a > 65504 ? result == INT32_MAX
;@         : a < -65504 ? result == INT32_MIN
;@         : result == (int32_t)a;
;@     tests
;@         exhaustive;
;===------------------------------------------------------------------------===;
___fixhfsi:
    ld      c, h
__hfsi_convert:
    ld      a, h
    and     #0x7C
    rra
    rra
    sub     #15
    jr      c, __hfsi_zero      ; below 1
    ld      b, a
    ld      a, h
    and     #0x03
    or      #0x04               ; implicit bit
    ld      h, a
    ; HL is the result for an exponent of 25
    ld      a, b
    sub     #10
    jr      c, __hfsi_right
    jr      z, __hfsi_sign
    cp      #6
    jr      z, __hfsi_special
    ld      b, a
__hfsi_left:
    add     hl, hl
    djnz    __hfsi_left
    jr      __hfsi_sign
__hfsi_special:
    ld      a, h
    xor     #0x04
    or      l
    jr      nz, __hfsi_zero     ; NaN
    sla     c
    sbc     a, a
    cpl
    ld      d, a
    ld      e, a
    ld      l, a
    ld      h, a
    bit     7, c
    ret     z                   ; unsigned
    xor     #0x80
    ld      h, a
    ret
__hfsi_byte:
    ; Shift right by 8 to 10: a byte at once
    ld      l, h
    ld      h, #0
    jr      nz, __hfsi_shift
    jr      __hfsi_sign
__hfsi_right:
    cpl                     ; A = shift - 1
    sub     #7
    jr      nc, __hfsi_byte
    add     a, #8
__hfsi_shift:
    ld      b, a
__hfsi_bit:
    srl     h
    rr      l
    djnz    __hfsi_bit
__hfsi_sign:
    ex      de, hl
    ld      hl, #0
    bit     7, c
    ret     z
    ; HLDE = -DE
    or      a
    sbc     hl, de
    ex      de, hl
    sbc     hl, hl
    ret
