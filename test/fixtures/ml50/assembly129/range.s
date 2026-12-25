.intel_syntax noprefix
.text
.globl range_step
.type range_step, @function
range_step:
    movzx eax, BYTE PTR [rdi]
    add al, BYTE PTR [rdi+1]
    setc BYTE PTR [rdi+2]
    seto BYTE PTR [rdi+3]
    setz BYTE PTR [rdi+4]
    sets BYTE PTR [rdi+5]
    cmp al, -32
    jl .Llow
    cmp al, 100
    ja .Lhigh
    mov BYTE PTR [rdi], al
    xor eax, eax
    ret
.Llow:
    mov eax, 1
    ret
.Lhigh:
    mov eax, 2
    ret
.size range_step, .-range_step
.section .note.GNU-stack,"",@progbits
