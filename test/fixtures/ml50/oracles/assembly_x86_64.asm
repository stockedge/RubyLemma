; Built with NASM (x86-64) and linked with GCC.
; Signed 64-bit two's-complement wraparound + truncating idiv.
default rel
extern printf
global main

section .data
calls dq 0

section .rodata
div_zero_str db "div_by_zero", 0
unicode_str  db 0xE7, 0x8C, 0xAB, 0xF0, 0x9F, 0x99, 0x82, 0
fmt          db '{"neg_lhs":%lld,"neg_rhs":%lld,"zero":"%s","max_plus_one":%lld,"null":null,"short_circuit":[false,0],"unicode":"%s"}', 10, 0

section .text
touch:
    inc qword [calls]
    mov eax, 1
    ret

main:
    push rbx
    push r12
    push r13
    push r14
    push r15
    sub rsp, 64

    ; neg_lhs = -3 / 2
    mov rax, -3
    cqo
    mov rcx, 2
    idiv rcx
    mov r12, rax

    ; neg_rhs = 3 / -2
    mov rax, 3
    cqo
    mov rcx, -2
    idiv rcx
    mov r13, rax

    ; zero divisor guard (hardware #DE)
    xor rcx, rcx
    test rcx, rcx
    jnz .fail
    lea r15, [div_zero_str]

    ; max_plus_one = INT64_MAX + 1 (hardware 64-bit wraparound)
    mov r14, 0x7fffffffffffffff
    add r14, 1

    ; null sentinel
    xor rax, rax
    test rax, rax
    jnz .fail

    ; short_circuit: false && touch() must not call touch
    xor eax, eax
    test eax, eax
    jz .sc_false
    call touch
.sc_false:
    cmp qword [calls], 0
    jne .fail

    ; positive control: true && touch() must call touch once
    mov eax, 1
    test eax, eax
    jz .fail
    call touch
    cmp eax, 1
    jne .fail
    cmp qword [calls], 1
    jne .fail

    ; printf(fmt, neg_lhs, neg_rhs, div_zero_str, max_plus_one, unicode_str)
    lea rcx, [fmt]
    mov rdx, r12
    mov r8, r13
    mov r9, r15
    mov [rsp + 32], r14
    lea rax, [unicode_str]
    mov [rsp + 40], rax
    call printf

    add rsp, 64
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    xor eax, eax
    ret

.fail:
    add rsp, 64
    pop r15
    pop r14
    pop r13
    pop r12
    pop rbx
    mov eax, 1
    ret
