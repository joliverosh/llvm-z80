; SPDX-License-Identifier: Zlib OR Apache-2.0 WITH LLVM-exception OR MIT
    .area   _CODE
    .globl  ___fixhfsi
    .globl  ___fixunshfsi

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
    ld      h, d
    res     7, d
    call    ___fixunshfsi
    res     7, d            ; infinity: 0x7FFFFFFF
    bit     7, h
    ret     z
    ; Negate. A and E are 0xFF for infinity and 0 otherwise, so this is
    ; 0xFFFFFFFF - 0x7FFFFFFF or 0 - DEBC.
    sub     c
    ld      c, a
    ld      a, e
    sbc     a, b
    ld      b, a
    ld      a, e
    sbc     a, d
    ld      d, a
    sbc     a, a
    ld      e, a
    ret

;===------------------------------------------------------------------------===;
;@ uint32_t __fixunshfsi(_Float16 a)
;@     ensures
;@         a != a || a <= 0 ? result == 0
;@         : a > 65504 ? result == UINT32_MAX
;@         : result == (uint32_t)a;
;@     tests
;@         exhaustive;
;===------------------------------------------------------------------------===;
; __fixhfsi needs A = E on return, and H unchanged.
___fixunshfsi:
    ld      a, d
    add     a, a
    jr      c, __hfsi_fill      ; negative
    cp      #0x3C * 2
    jr      c, __hfsi_fill      ; below 1
    rra
    ld      d, #0
    ld      c, d
    ; A = biased exponent, E:C = mantissa from the top bit down
    rra
    rr      e
    rr      c
    rra
    rr      e
    rr      c
    sub     #31
    jr      nc, __hfsi_special
    rr      e               ; the carry is the implicit bit
    rr      c
    ld      b, e
    ld      e, d
    ; Shift BC right by 30 - exponent.
    cpl
    sub     #8
    jr      nc, __hfsi_byte
    add     a, #8
    ret     z
__hfsi_bit:
    srl     b
    rr      c
    dec     a
    jr      nz, __hfsi_bit
    ret
__hfsi_byte:
    ld      c, b
    ld      b, d
    ret     z
    jr      __hfsi_bit
__hfsi_special:
    ld      a, e
    or      c
    add     a, #0xFF        ; carry if NaN
__hfsi_fill:
    ; 0 if carry, 0xFFFFFFFF otherwise
    ccf
    sbc     a, a
    ld      b, a
    ld      c, a
    ld      d, a
    ld      e, a
    ret
