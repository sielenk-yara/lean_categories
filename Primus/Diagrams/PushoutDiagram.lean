import Primus.Core.Category
import Primus.Core.Functor
import Primus.Limits.CoLim


inductive PushoutOb: Type
  | A: PushoutOb
  | B₁: PushoutOb
  | B₂: PushoutOb
deriving DecidableEq, Inhabited

inductive PushoutHom: PushoutOb -> PushoutOb -> Type
  | idA: PushoutHom PushoutOb.A PushoutOb.A
  | idB₁: PushoutHom PushoutOb.B₁ PushoutOb.B₁
  | idB₂: PushoutHom PushoutOb.B₂ PushoutOb.B₂
  | f₁: PushoutHom PushoutOb.A PushoutOb.B₁
  | f₂: PushoutHom PushoutOb.A PushoutOb.B₂
deriving DecidableEq

def pushoutId(X: PushoutOb): PushoutHom X X :=
  match X with
  | PushoutOb.A => PushoutHom.idA
  | PushoutOb.B₁ => PushoutHom.idB₁
  | PushoutOb.B₂ => PushoutHom.idB₂

def pushoutComp{X Y Z: PushoutOb}(g: PushoutHom Y Z)(f: PushoutHom X Y): PushoutHom X Z :=
  match f, g with
  | PushoutHom.idB₁, PushoutHom.idB₁ => PushoutHom.idB₁
  | PushoutHom.f₁, PushoutHom.idB₁ => PushoutHom.f₁
  | PushoutHom.f₂, PushoutHom.idB₂ => PushoutHom.f₂
  | PushoutHom.idB₂, PushoutHom.idB₂ => PushoutHom.idB₂
  | PushoutHom.idA, PushoutHom.f₁ => PushoutHom.f₁
  | PushoutHom.idA, PushoutHom.f₂ => PushoutHom.f₂
  | PushoutHom.idA, PushoutHom.idA => PushoutHom.idA

@[simp] theorem pushoutIdA: PushoutHom.idA = pushoutId PushoutOb.A := rfl
@[simp] theorem pushoutIdB₁: PushoutHom.idB₁ = pushoutId PushoutOb.B₁ := rfl
@[simp] theorem pushoutIdB₂: PushoutHom.idB₂ = pushoutId PushoutOb.B₂ := rfl

@[simp] theorem pushoutLeftId {X Y: PushoutOb}(f: PushoutHom X Y): pushoutComp (pushoutId Y) f = f := by
  cases f <;> rfl

@[simp] theorem pushoutRightId {X Y: PushoutOb}(f: PushoutHom X Y): pushoutComp f (pushoutId X) = f := by
  cases f <;> rfl

def pushoutDiagram: Cat.{1, 1} := {
  Ob := PushoutOb,
  Hom := PushoutHom,
  id := pushoutId,
  compose := pushoutComp,
  left_id := pushoutLeftId,
  right_id := pushoutRightId,
  assoc h g f := by
    cases g <;> cases f <;> simp
}


def pushoutFunctor{CC: Cat}{A B₁ B₂: CC.Ob}
    (f₁: CC.Hom A B₁)(f₂: CC.Hom A B₂): Fun pushoutDiagram CC := {
  onOb X := match X with
    | PushoutOb.A => A
    | PushoutOb.B₁ => B₁
    | PushoutOb.B₂ => B₂,
  onHom f := match f with
    | PushoutHom.idA => CC.id A
    | PushoutHom.idB₁ => CC.id B₁
    | PushoutHom.idB₂ => CC.id B₂
    | PushoutHom.f₁ => f₁
    | PushoutHom.f₂ => f₂
  preserves_id{X} := by
    cases X <;> rfl,
  preserves_compose{X Y Z g f} := by
    cases g <;> cases f <;> simp <;> rfl
}

def Pushout{CC: Cat}{A B₁ B₂: CC.Ob}
    (f₁: CC.Hom A B₁)(f₂: CC.Hom A B₂) :=
  CoLim (pushoutFunctor f₁ f₂)
