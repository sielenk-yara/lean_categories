import Primus.Core.Category
import Primus.Core.Functor
import Primus.Limits.CoLim


inductive PushoutOb: Type
  | A₁: PushoutOb
  | A₂: PushoutOb
  | B: PushoutOb
deriving DecidableEq, Inhabited

inductive PushoutHom: PushoutOb -> PushoutOb -> Type
  | idA₁: PushoutHom PushoutOb.A₁ PushoutOb.A₁
  | idA₂: PushoutHom PushoutOb.A₂ PushoutOb.A₂
  | idB: PushoutHom PushoutOb.B PushoutOb.B
  | f₁: PushoutHom PushoutOb.B PushoutOb.A₁
  | f₂: PushoutHom PushoutOb.B PushoutOb.A₂
deriving DecidableEq

def pushoutId(A: PushoutOb): PushoutHom A A :=
  match A with
  | PushoutOb.A₁ => PushoutHom.idA₁
  | PushoutOb.A₂ => PushoutHom.idA₂
  | PushoutOb.B => PushoutHom.idB

def pushoutComp{X Y Z: PushoutOb}(g: PushoutHom Y Z)(f: PushoutHom X Y): PushoutHom X Z :=
  match f, g with
  | PushoutHom.idA₁, PushoutHom.idA₁ => PushoutHom.idA₁
  | PushoutHom.f₁, PushoutHom.idA₁ => PushoutHom.f₁
  | PushoutHom.f₂, PushoutHom.idA₂ => PushoutHom.f₂
  | PushoutHom.idA₂, PushoutHom.idA₂ => PushoutHom.idA₂
  | PushoutHom.idB, PushoutHom.f₁ => PushoutHom.f₁
  | PushoutHom.idB, PushoutHom.f₂ => PushoutHom.f₂
  | PushoutHom.idB, PushoutHom.idB => PushoutHom.idB

@[simp] theorem pushoutIdA₁: PushoutHom.idA₁ = pushoutId PushoutOb.A₁ := rfl
@[simp] theorem pushoutIdA₂: PushoutHom.idA₂ = pushoutId PushoutOb.A₂ := rfl
@[simp] theorem pushoutIdB: PushoutHom.idB = pushoutId PushoutOb.B := rfl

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


def pushoutFunctor{CC: Cat}{A₁ A₂ B: CC.Ob}
    (f₁: CC.Hom B A₁)(f₂: CC.Hom B A₂): Fun pushoutDiagram CC := {
  onOb A := match A with
    | PushoutOb.A₁ => A₁
    | PushoutOb.A₂ => A₂
    | PushoutOb.B => B,
  onHom f := match f with
    | PushoutHom.idA₁ => CC.id A₁
    | PushoutHom.idA₂ => CC.id A₂
    | PushoutHom.idB => CC.id B
    | PushoutHom.f₁ => f₁
    | PushoutHom.f₂ => f₂
  preserves_id{X} := by
    cases X <;> rfl,
  preserves_compose{X Y Z g f} := by
    cases g <;> cases f <;> simp <;> rfl
}

def Pushout{CC: Cat}{A₁ A₂ B: CC.Ob}
    (f₁: CC.Hom B A₁)(f₂: CC.Hom B A₂) :=
  CoLim (pushoutFunctor f₁ f₂)
