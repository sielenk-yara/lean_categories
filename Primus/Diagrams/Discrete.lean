import Primus.Core.Category
import Primus.Core.Functor
import Primus.Limits.Lim
import Primus.Limits.CoLim


def discreteCat.{n}(X: Sort n): Cat.{n, 0} := {
  Ob := X
  Hom := Eq
  id A := rfl
  compose g f := Eq.trans f g
  left_id f := rfl
  right_id f := rfl
  assoc h g f := by
    simp
}

def discreteFunctor.{n}{X: Sort n}{CC: Cat}(p: X → CC.Ob):
  Fun (discreteCat X) CC
:= {
  onOb := p
  onHom h := h ▸ CC.id _
  preserves_id := rfl
  preserves_compose{_ _ _ g f} := by
    subst g f
    exact (CC.left_id _).symm
}

def Product.{n}{X: Sort n}{CC: Cat}(p: X → CC.Ob) :=
  Lim (discreteFunctor p)

def CoProduct.{n}{X: Sort n}{CC: Cat}(p: X → CC.Ob) :=
  CoLim (discreteFunctor p)
