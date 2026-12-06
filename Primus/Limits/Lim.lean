import Primus.Core.Category
import Primus.Limits.Cone


abbrev Lim{JJ CC: Cat}(F: Fun JJ CC) :=
  TerminalObject (coneCat F)

def Lim.mk{JJ CC: Cat}(F: Fun JJ CC)
  N π (H1: IsCone F (N:=N) π)
  (u:  ∀{N'} π',    IsCone F (N:=N') π'  -> CC.Hom N' N)
  (H2: ∀{N'} π' (H: IsCone F (N:=N') π') h, (∀ J, π J ≪ h = π' J) ↔ h = u π' H):
  Lim F
:= {
  T          := ⟨N, π, H1⟩
  isTerminal := {
    u X        := ⟨u X.π X.comm, (H2 X.π X.comm _).2 rfl⟩
    unique X g := ConeHom.ext ((H2 X.π X.comm g.h).1 g.fac)
  }
}

def Lim.lift{JJ CC}{F: Fun JJ CC}(L: Lim F){N'}(π': ∀ J, CC.Hom N' (F J))(H: IsCone F π'):
  CC.Hom N' L.T.N
:=
  (L.u (ConeOb.mk N' π' H)).h

@[simp] theorem Lim.fac{JJ CC}{F: Fun JJ CC}(L: Lim F){N'}(π': ∀ J, CC.Hom N' (F J))(H: IsCone F π'):
  ∀ J, L.T.π J ≪ L.lift π' H = π' J
:=
  (L.u (ConeOb.mk N' π' H)).fac

@[ext] theorem Lim.hom_ext{JJ CC}{F: Fun JJ CC}(L: Lim F){X}{h₁ h₂: CC.Hom X L.T.N}:
  (∀ J, L.T.π J ≪ h₁ = L.T.π J ≪ h₂) → h₁ = h₂
:= by
  let FF := coneCat F
  intro H
  let A : FF.Ob        := ⟨X, (L.T.π · ≪ h₁), λ f => by rw [CC.assoc, L.T.comm f]⟩
  let f₁: FF.Hom A L.T := ⟨h₁, λ _ => rfl⟩
  let f₂: FF.Hom A L.T := ⟨h₂, λ J => (H J).symm⟩

  exact congrArg ConeHom.h (TerminalObject.hom_ext L f₁ f₂)

theorem Lim.lift_unique{JJ CC}{F: Fun JJ CC}(L: Lim F){N'}(π': ∀ J, CC.Hom N' (F J))(H: IsCone F π'){h: CC.Hom N' L.T.N}:
  (∀ J, L.T.π J ≪ h = π' J) ↔ h = L.lift π' H
:= by
  constructor
  · intro H2
    apply L.hom_ext
    intro J
    rw [H2 J, L.fac]
  · exact λ H2 J => H2 ▸ L.fac π' H J
