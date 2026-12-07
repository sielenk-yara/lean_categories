import Primus.Core.Category
import Primus.Core.Functor


variable {JJ CC: Cat}(F: Fun JJ CC)

abbrev IsCone{N}(π: ∀J, N ⟶ F J): Prop :=
  ∀{J₁ J₂}(f: J₁ ⟶ J₂), F.onHom f ≪ π J₁ = π J₂

@[ext]
structure ConeOb: Sort _ where
  N: CC.Ob
  π J : N ⟶ F J
  comm: IsCone F π

attribute [simp] ConeOb.comm


@[ext]
structure ConeHom{F: Fun JJ CC}(X Y: ConeOb F): Sort _ where
  h: X.N ⟶ Y.N
  fac: ∀J, Y.π J ≪ h = X.π J

attribute [simp] ConeHom.fac


def coneCat: Cat := {
  Ob := ConeOb F,
  Hom := ConeHom,
  id X := ⟨𝟙 X.N, by
    intro J
    rw [CC.right_id]
  ⟩
  compose g f := ⟨g.h ≪ f.h, by
    intro J
    rw [CC.assoc, g.fac, f.fac]
  ⟩
  left_id f := by
    simp only [Cat.left_id]
  right_id f := by
    simp only [Cat.right_id]
  assoc h g f := by
    simp only [Cat.assoc]
}

@[simp] theorem coneCatOb {F: Fun JJ CC}: ConeOb F = (coneCat F).Ob  := rfl
@[simp] theorem coneCatHom{F: Fun JJ CC}: ConeHom  = (coneCat F).Hom := rfl
