import Primus.Core.Category
import Primus.Core.Isomorphism


structure IsInitial{CC: Cat}(I: CC.Ob): Sort _ where
  u X: I ⟶ X
  unique X g: g = u X

instance{CC: Cat}{I: CC.Ob}: Subsingleton (IsInitial I) where
  allEq H₁ H₂ := by
    let ⟨u₁, _⟩ := H₁
    let ⟨u₂, H⟩ := H₂
    congr
    funext X
    apply H

structure InitialObject(CC: Cat): Sort _ where
  I: CC.Ob
  isInitial: IsInitial I

abbrev InitialObject.u{CC: Cat}(I: InitialObject CC) :=
  I.isInitial.u

abbrev InitialObject.unique{CC: Cat}(I: InitialObject CC) :=
  I.isInitial.unique

attribute [coe] InitialObject.I
instance{CC}: Coe (InitialObject CC) CC.Ob where
  coe i := i.I

theorem InitialObject.hom_ext{CC: Cat}(I: InitialObject CC){X: CC.Ob}
  (f₁ f₂: I ⟶ X): f₁ = f₂
:=
  Eq.trans (I.unique X f₁) (Eq.symm (I.unique X f₂))

@[ext]
theorem InitialObject.ext{CC: Cat}{A B: InitialObject CC}:
  A.I = B.I → A = B
:= by
  let ⟨I, Ha⟩ := A
  let ⟨I', Hb⟩ := B
  simp
  intro H
  constructor
  . assumption
  . subst H
    apply Subsingleton.helim rfl

def InitialObject.iso{CC: Cat}(A B: InitialObject CC):
  A.I ≅ B.I
:= {
  f := A.u B
  g := B.u A
  gf_is_id := A.hom_ext _ _
  fg_is_id := B.hom_ext _ _
}
