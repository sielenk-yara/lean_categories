import Primus.Core.Category
import Primus.Core.Isomorphism
import Primus.Core.Functor
import Primus.Core.NatTrans


def Cat.core(CC: Cat): Cat := {
  Ob := CC.Ob,
  Hom := CC.Iso,
  id := id_as_iso,
  compose g := g.compose,
  left_id f := by
    ext
    simp only [Cat.Iso.compose, id_as_iso, Cat.left_id]
  right_id f := by
    ext
    simp only [Cat.Iso.compose, id_as_iso, Cat.right_id]
  assoc h g f:= by
    ext
    simp only [Cat.Iso.compose, Cat.assoc]
}

namespace Cat.core
  @[ext]
  theorem hom_ext{CC: Cat}{A B: CC.core.Ob}{i₁ i₂: A ⟶ B}:
    i₁.f = i₂.f → i₁ = i₂
  := Cat.Iso.ext

  @[simp]
  theorem compose_f{CC: Cat}{A B C: CC.core.Ob}(g: B ⟶ C)(f: A ⟶ B):
    (g ≪ f).f = g.f ≪ f.f
  := rfl

  @[simp]
  theorem id_f{CC: Cat}(A: CC.core.Ob):
    (CC.core.id A).f = 𝟙
  := rfl
end Cat.core


def Fun.core{CC DD: Cat}(F: Fun CC DD): Fun CC.core DD.core := {
  onOb := F
  onHom := F.onIso
  preserves_id := Cat.core.hom_ext F.preserves_id
  preserves_compose := Cat.core.hom_ext F.preserves_compose
}


def Cat.core_inclusion CC: Fun CC.core CC := {
  onOb A := A
  onHom i := i.f
  preserves_id := (Cat.core.id_f _).symm
  preserves_compose := Cat.core.compose_f _ _
}

theorem Cat.core_inclusion.faithful(CC: Cat):
  CC.core_inclusion.IsFaithful
:= by
  intros A B f₁ f₂ H
  apply Cat.Iso.ext H


def Cat.core_functor: Fun categoryCat categoryCat := {
  onOb := Cat.core
  onHom := Fun.core
  preserves_id := by
    intro A
    rfl
  preserves_compose := by
    intros A B C g f
    rfl
}

theorem Fun.core_inclusion_naturality{CC DD: Cat}(F: Fun CC DD):
  DD.core_inclusion.compose F.core = F.compose CC.core_inclusion
:= by
  ext A B i <;> rfl

def NaturalTransformation.core:
  NaturalTransformation Cat.core_functor (Fun.id categoryCat)
:= {
  η := Cat.core_inclusion,
  naturality := Fun.core_inclusion_naturality
}
