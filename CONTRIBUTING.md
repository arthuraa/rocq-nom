# Style guidelines

- Lines are capped at 80 characters.

- Prefer MathComp general style guidelines, naming conventions and tactics.

- Lock definitions with `HB.lock` rather than `locked_with`, and unfold them
  with `foo.unlock`.  Since `HB.lock` cannot be used inside a section, close
  the section, lock the definition with the section variables as explicit
  parameters, and reopen it.
