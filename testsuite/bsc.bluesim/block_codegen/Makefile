# for "make clean" to work everywhere

CONFDIR = $(realpath ../..)

DONTKEEPFILES = simfiles enabled enabled_fail enabled_use sub_cg hierA hierB \
	top_link top_env top_warm top_e2e \
	top_only bdpifan stale stale_opts extern extern_opts \
	param_cg param_use multi

DONTKEEPFILES += prune prune_full prune_chk

include $(CONFDIR)/clean.mk
