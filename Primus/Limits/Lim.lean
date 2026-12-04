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
  T := ⟨N, π, H1⟩
  u X := ⟨u X.π X.comm, (H2 X.π X.comm _).2 rfl⟩
  unique X g := ConeHom.ext ((H2 X.π X.comm g.h).1 g.fac)
}
