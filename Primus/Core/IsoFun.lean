import Primus.Core.Category
import Primus.Core.Functor
import Primus.Core.NatTrans
import Primus.Core.Core
import Primus.Core.Opposite


structure IsoFun(CC DD: Cat): Sort _ where
  F : Fun CC DD
  G : Fun DD CC
  GF_is_id : G.compose F = Fun.id CC
  FG_is_id : F.compose G = Fun.id DD

def IsoFun.inverse{CC DD: Cat}(I: IsoFun CC DD): IsoFun DD CC :=
  ⟨I.G, I.F, I.FG_is_id, I.GF_is_id⟩

def IsoFun.ofIso{CC DD}(i: categoryCat.Iso CC DD): IsoFun CC DD :=
  ⟨i.f, i.g, i.gf_is_id, i.fg_is_id⟩

def IsoFun.toIso{CC DD}(I: IsoFun CC DD): categoryCat.Iso CC DD :=
  ⟨I.F, ⟨I.G, I.GF_is_id, I.FG_is_id⟩⟩

def IsoFun.refl(CC: Cat): IsoFun CC CC :=
  ⟨Fun.id CC, Fun.id CC, rfl, rfl⟩

abbrev IsoFun.symm{CC DD: Cat} :=
  @IsoFun.inverse CC DD

def IsoFun.trans{AA BB CC: Cat}(F: IsoFun AA BB)(G: IsoFun BB CC): IsoFun AA CC :=
  IsoFun.ofIso (F.toIso.trans G.toIso)

instance: Trans IsoFun IsoFun IsoFun where trans := IsoFun.trans


attribute [coe] IsoFun.F
instance{CC DD}: Coe (IsoFun CC DD) (Fun CC DD) where
  coe I := I.F

@[ext]
theorem IsoFun.ext{CC DD: Cat}{I₁ I₂: IsoFun CC DD}:
  I₁.F = I₂.F → I₁ = I₂
:= by
  let ⟨F₁, G₁, HFG₁, HGF₁⟩ := I₁
  let ⟨F₂, G₂, HFG₂, HGF₂⟩ := I₂
  simp only [mk.injEq]
  intro H1
  and_intros
  . assumption
  . rw [←Fun.left_id G₁, ←HFG₂, ←H1, ←Fun.assoc, HGF₁, Fun.right_id]

@[simp]
theorem Fun.onIso_f{CC DD: Cat}(F: Fun CC DD){A B: CC.Ob}(i: CC.Iso A B):
  (F.onIso i).f = F.onHom i.f
:= by
  cases i
  rfl

def Cat.opOpIso(CC: Cat): IsoFun (op (op CC)) CC :=
  IsoFun.refl CC

def Cat.core.opIso(CC: Cat): IsoFun (op CC.core) CC.core :=
  ⟨
    {
      onOb A := A
      onHom f := f.inverse
      preserves_id := rfl
      preserves_compose := rfl
    },
    {
      onOb A := A
      onHom f := f.inverse
      preserves_id := rfl
      preserves_compose := rfl
    },
    rfl,
    rfl
  ⟩
