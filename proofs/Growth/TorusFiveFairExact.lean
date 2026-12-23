import TorusFiveFairBudget
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

def tight (p:ℕ) := 2^lo p+13*3^mid p < 15*(p+1)

theorem fails (hp:p.Prime) (big:41≤p) (h:tight p) : ¬Corner p := by
  intro g
  obtain ⟨F⟩ := board hp big g
  exact Nat.not_le_of_lt h (limits F)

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

theorem width474 : IsLeast {M | SetPeriod 474 M} 1164720384 :=
  (least (p:=79) (by decide) (by decide) (by decide) (by decide)).1

theorem width13074 : IsLeast {M | SetPeriod 13074 M} 765589020696576 :=
  (least (p:=2179) (by decide) (by decide) (by decide) (by decide)).1

theorem width118086 : IsLeast {M | SetPeriod 118086 M} 4496846417812979712 :=
  (least (p:=19681) (by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H : ∀ i:Fin 141, 2 ≤ i.val → ¬ i.val ∣ 19681 := by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h) (by decide) (by decide) (by decide)).1

theorem width1446 : exactFormula 1446=65035851264 ∨ exactFormula 1446=130071702528 :=
  sharp_choices (p:=241) (by decide) (by decide) (by decide)

#print axioms sharp_heights
#print axioms sharp_peak
#print axioms least
#print axioms width474
#print axioms width13074
#print axioms width118086
#print axioms width1446
end Torus.Duplex.Fair
