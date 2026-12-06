import Primus.Core.Category
import Primus.Limits.CoCone


abbrev CoLim{JJ CC: Cat}(F: Fun JJ CC) :=
  InitialObject (coConeCat F)

def CoLim.mk{JJ CC: Cat}(F: Fun JJ CC)
  N π (H1: IsCoCone F (N:=N) π)
  (u:  ∀{N'} π',    IsCoCone F (N:=N') π'  -> CC.Hom N N')
  (H2: ∀{N'} π' (H: IsCoCone F (N:=N') π') h, (∀ J, h ≪ π J = π' J) ↔ h = u π' H):
  CoLim F
:= {
  I         := ⟨N, π, H1⟩
  isInitial := {
    u X        := ⟨u X.π X.comm, (H2 X.π X.comm _).2 rfl⟩
    unique X g := CoConeHom.ext ((H2 X.π X.comm g.h).1 g.fac)
  }
}

def CoLim.lift{JJ CC}{F: Fun JJ CC}(L: CoLim F){N'}(π': ∀ J, CC.Hom (F J) N')(H: IsCoCone F π'):
  CC.Hom L.I.N N'
:=
  (L.u (CoConeOb.mk N' π' H)).h

@[simp] theorem CoLim.fac{JJ CC}{F: Fun JJ CC}(L: CoLim F){N'}(π': ∀ J, CC.Hom (F J) N')(H: IsCoCone F π'):
  ∀ J, L.lift π' H ≪ L.I.π J = π' J
:=
  (L.u (CoConeOb.mk N' π' H)).fac

@[ext] theorem CoLim.hom_ext{JJ CC}{F: Fun JJ CC}(L: CoLim F){X}{h₁ h₂: CC.Hom L.I.N X}:
  (∀ J, h₁ ≪ L.I.π J = h₂ ≪ L.I.π J) → h₁ = h₂
:= by
  let FF := coConeCat F
  intro H
  let A : FF.Ob        := ⟨X, (h₁ ≪ L.I.π ·), λ f => by rw [← CC.assoc, L.I.comm f]⟩
  let f₁: FF.Hom L.I A := ⟨h₁, λ _ => rfl⟩
  let f₂: FF.Hom L.I A := ⟨h₂, λ J => (H J).symm⟩

  exact congrArg CoConeHom.h (InitialObject.hom_ext L f₁ f₂)

theorem CoLim.lift_unique{JJ CC}{F: Fun JJ CC}(L: CoLim F){N'}(π': ∀ J, CC.Hom (F J) N')(H: IsCoCone F π'){h: CC.Hom L.I.N N'}:
  (∀ J, h ≪ L.I.π J = π' J) ↔ h = L.lift π' H
:= by
  constructor
  · intro H2
    apply L.hom_ext
    intro J
    rw [H2 J, L.fac]
  · exact λ H2 J => H2 ▸ L.fac π' H J
