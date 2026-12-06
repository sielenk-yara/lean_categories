import Primus.Core.Category
import Primus.Core.Isomorphism


structure IsTerminal{CC: Cat}(T: CC.Ob): Sort _ where
  u X: X ⟶ T
  unique X g: g = u X

instance{CC: Cat}{T: CC.Ob}: Subsingleton (IsTerminal T) where
  allEq H₁ H₂ := by
    let ⟨u₁, _⟩ := H₁
    let ⟨u₂, H⟩ := H₂
    congr
    funext X
    apply H

structure TerminalObject(CC: Cat): Sort _ where
  T: CC.Ob
  isTerminal: IsTerminal T

abbrev TerminalObject.u{CC: Cat}(T: TerminalObject CC) :=
  T.isTerminal.u

abbrev TerminalObject.unique{CC: Cat}(T: TerminalObject CC) :=
  T.isTerminal.unique

attribute [coe] TerminalObject.T
instance{CC}: Coe (TerminalObject CC) CC.Ob where
  coe t := t.T

theorem TerminalObject.hom_ext{CC: Cat}(T: TerminalObject CC){X: CC.Ob}
  (f₁ f₂: X ⟶ T): f₁ = f₂
:=
  Eq.trans (T.unique X f₁) (Eq.symm (T.unique X f₂))

@[ext]
theorem TerminalObject.ext{CC: Cat}{A B: TerminalObject CC}:
  A.T = B.T → A = B
:= by
  let ⟨T, ha, Ha⟩ := A
  let ⟨T', hb, Hb⟩ := B
  simp only [mk.injEq]
  intro H
  constructor
  · assumption
  · subst H
    apply Subsingleton.helim rfl

def TerminalObject.iso{CC: Cat}(A B: TerminalObject CC):
  A.T ≅ B.T
:= {
  f := B.u A
  g := A.u B
  gf_is_id := A.hom_ext _ _
  fg_is_id := B.hom_ext _ _
}
