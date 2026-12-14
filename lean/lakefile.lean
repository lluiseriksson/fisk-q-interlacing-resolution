import Lake
open Lake DSL

package fiskQInterlacing where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib FiskQInterlacing where

lean_lib AuditAxioms where
