/* One segment for the whole file: a program as small as possible, for a proof by evaluation. */
ENTRY(kept)
PHDRS { text PT_LOAD FILEHDR PHDRS FLAGS(5); stack PT_GNU_STACK FLAGS(6); }
SECTIONS {
  . = 0x400000 + SIZEOF_HEADERS;
  .text : { *(.text .text.*) } :text
  /DISCARD/ : { *(.comment) *(.note*) }
}
