TOP = ../../..
include $(TOP)/platform.mk

vcd_null_api.cexe: vcd_null_api.c
	$(CC) $(CFLAGS) $< -o $@ -ldl

.PHONY: run-vcd-null-api
run-vcd-null-api: vcd_null_api.cexe
	./vcd_null_api.cexe
