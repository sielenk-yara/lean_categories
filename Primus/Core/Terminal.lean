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

structure Cat.TerminalOb(CC: Cat): Sort _ where
  T: CC.Ob
  isTerminal: IsTerminal T

abbrev Cat.TerminalOb.u{CC: Cat}(T: CC.TerminalOb) :=
  T.isTerminal.u

abbrev Cat.TerminalOb.unique{CC: Cat}(T: CC.TerminalOb) :=
  T.isTerminal.unique

attribute [coe] Cat.TerminalOb.T
instance{CC}: Coe (Cat.TerminalOb CC) CC.Ob where
  coe t := t.T

theorem Cat.TerminalOb.hom_ext{CC: Cat}(T: CC.TerminalOb){X: CC.Ob}
  (f₁ f₂: X ⟶ T): f₁ = f₂
:=
  Eq.trans (T.unique X f₁) (Eq.symm (T.unique X f₂))

@[ext]
theorem Cat.TerminalOb.ext{CC: Cat}{A B: CC.TerminalOb}:
  A.T = B.T → A = B
:= by
  let ⟨T, Ha⟩ := A
  let ⟨T', Hb⟩ := B
  simp only [mk.injEq]
  intro H
  constructor
  · assumption
  · exact Subsingleton.helim (congrArg IsTerminal H) Ha Hb

def Cat.TerminalOb.iso{CC: Cat}(A B: CC.TerminalOb):
  A.T ≅ B.T
:= {
  f := B.u A
  isIso := {
    inverse := A.u B
    inverse_f := A.hom_ext _ _
    f_inverse := B.hom_ext _ _
  }
}
