.global _start
.text
_start:
    mov $500, %eax
    cmp $500, %eax
    setle %bl
    add $48, %bl
    push %rbx
    mov $1, %eax
    mov $1, %edi
    mov %rsp, %rsi
    mov $1, %edx
    syscall
    mov $60, %eax
    xor %edi, %edi
    syscall
