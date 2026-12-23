import TorusFiveInkMixed
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
theorem three13 (hp:p.Prime) (big:160≤p) (hv:p+1≤13^b) (tight:13^b<p+7)
    (lo:p+1≤2^a) (mid:2^a<cost p b) (hi:cost p b≤2^(a+1))
    (top:13*(p+1)≤2^(a+3)) :
    exactFormula (26*p)=p^2*(2^(a+1)*13^(b+2)) ∨
    exactFormula (26*p)=p^2*(2^(a+2)*13^(b+2)) ∨
    exactFormula (26*p)=p^2*(2^(a+3)*13^(b+2)) := by
  have l:=jump_cost hp (q:=13) (by decide) (by decide) big (at13 hp big hv tight) lo mid hi hv
  have h:=Ridge.ceiling hp (q:=13) (by decide) (by decide) big top hv
  obtain ⟨d,E⟩:=l
  rw [E,show p^2*(2^(a+3)*13^(b+2))=p^2*(2^(a+1)*13^(b+2))*4 by rw [pow_succ 2 (a+2),pow_succ 2 (a+1)];ring] at h
  have :=hp.pos
  have dd:=(show ∀z:ℕ,z∣4→z=1∨z=2∨z=4 from by intro z hz;have:=Nat.le_of_dvd (by decide:0<4) hz;interval_cases z <;> first | decide | contradiction) d ((mul_dvd_mul_iff_left (by positivity:p^2*(2^(a+1)*13^(b+2))≠0)).mp h)
  change exactFormula (2*13*p) = _ ∨ exactFormula (2*13*p) = _ ∨ exactFormula (2*13*p) = _
  rw [E]
  rcases dd with rfl|rfl|rfl
  · left;ring
  · right;left;rw [pow_succ 2 (a+1)];ring
  · right;right;rw [pow_succ 2 (a+2),pow_succ 2 (a+1)];ring

theorem heights4238 (hn:0<n) (cn:Nat.Coprime 163 n) :
    tau 4238 (n*163)=4264 ↔ 2249728∣n ∨ 7311616∣n :=
  all13 (b:=2) (by decide) (by decide) (by decide) (by decide) hn cn

theorem candidates4238 :
    exactFormula 4238 = 777049302016 ∨ exactFormula 4238 = 1554098604032 ∨
    exactFormula 4238 = 3108197208064 :=
  three13 (p:=163) (b:=2) (a:=9) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

#print axioms heights4238
#print axioms candidates4238

theorem heights4342 (hn:0<n) (cn:Nat.Coprime 167 n) :
    tau 4342 (n*167)=4368 ↔ 2249728∣n ∨ 7311616∣n :=
  all13 (b:=2) (by decide) (by decide) (by decide) (by decide) hn cn

theorem candidates4342 :
    exactFormula 4342 = 815654634496 ∨ exactFormula 4342 = 1631309268992 ∨
    exactFormula 4342 = 3262618537984 :=
  three13 (p:=167) (b:=2) (a:=9) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

#print axioms heights4342
#print axioms candidates4342

end Torus.Duplex.Gem
