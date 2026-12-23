import TorusFiveArborWeftBalance
namespace Torus.Duplex.Ridge.Balance
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

def tight (p:ℕ) := 2*2^lo p+5*3^mid p < 9*(p+1)

theorem fails (hp:p.Prime) (big:41≤p) (h:tight p) : ¬Corner p := by
  intro g
  obtain ⟨F⟩ := Fair.board hp big g
  let G:Board 3 (lo p) (mid p) (p+1):=⟨F.h,F.ok⟩
  exact Nat.not_le_of_lt h (G.balance_all (by omega))

theorem sharp_heights (hp:p.Prime) (big:41≤p) (h:tight p) (hn:0<n) (cn:p.Coprime n) :
    tau (6*p) (n*p)=6*(p+1) ↔ baseHeight p*2∣n ∨ baseHeight p*3∣n := by
  rw [heights hp big hn cn]
  have no := fails hp big h
  simp only [no,false_or]
  exact ⟨And.right,fun w => ⟨w.elim (fun f => (dvd_mul_right _ _).trans f)
    (fun f => (dvd_mul_right _ _).trans f),w⟩⟩

theorem sharp_peak (hp:p.Prime) (big:41≤p) (h:tight p) :
    IsLeast {T:ℕ | 0<T ∧ PeakPeriod p T} (baseHeight p*6) := by
  have P := peak_least hp big
  rwa [peak,ite_eq_right (fails hp big h)] at P

theorem sharp_choices (hp:p.Prime) (big:41≤p) (h:tight p) :
    exactFormula (6*p)=baseHeight p*6*p^2 ∨ exactFormula (6*p)=baseHeight p*12*p^2 :=
  no_corner hp big (fails hp big h)

theorem formula (hp:p.Prime) (big:41≤p) (h:tight p) (enough:3*(p+1)≤2*2^lo p) :
    exactFormula (6*p)=baseHeight p*6*p^2 :=
  no_corner_exact hp big (fails hp big h) enough

theorem least (hp:p.Prime) (big:41≤p) (h:tight p) (enough:3*(p+1)≤2*2^lo p) :
    IsLeast {M | SetPeriod (6*p) M} (baseHeight p*6*p^2) ∧
      ∀ M, SetPeriod (6*p) M → baseHeight p*6*p^2∣M := by
  have H := closed_all_widths (6*p) (by omega)
  rwa [detFormula_eq,formula hp big h enough] at H

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
instance (p:ℕ) : Decidable (tight p) := by unfold tight;infer_instance

theorem width438 : IsLeast {M | SetPeriod 438 M} 994519296 :=
  (least (p:=73) (by decide) (by decide) (by decide) (by decide)).1

theorem width3846 : IsLeast {M | SetPeriod 3846 M} 5520978413568 :=
  (least (p:=641) (by decide) (by decide) (by decide) (by decide)).1

theorem wider : ¬Pinned.tight 73 ∧ ¬Pinned.tight 641 := by decide

theorem includes (p:ℕ) (H:Pinned.tight p) : tight p:=by
  have E:p+1≤3^mid p:=Nat.le_pow_clog (by decide:1<3) _
  have B:p+1≤2^lo p:=Nat.le_pow_clog (by decide:1<2) _
  unfold Pinned.tight at H
  unfold tight
  omega

#print axioms includes
#print axioms sharp_heights
#print axioms sharp_peak
#print axioms least
#print axioms width438
#print axioms width3846
end Torus.Duplex.Ridge.Balance
