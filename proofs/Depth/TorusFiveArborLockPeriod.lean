import TorusFiveArborLockGlobal
namespace Torus.Duplex.Ridge.Lock
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

def tight (p:ℕ) := Mosaic.tight p ∨ 9*2^lo p + 13*3^mid p < 30*(p+1)

theorem fails (hp:p.Prime) (big:41≤p) (h:tight p) : ¬Corner p := by
  rcases h with h|h
  · exact Mosaic.fails hp big h
  intro g
  obtain ⟨F⟩ := Fair.board hp big g
  let G:Board 3 (lo p) (mid p) (p+1):=⟨F.h,F.ok⟩
  exact Nat.not_le_of_lt h (G.lock_all (by omega))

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
instance (p:ℕ) : Decidable (tight p) := by unfold tight Mosaic.tight;infer_instance


theorem width31818 : IsLeast {M | SetPeriod 31818 M} 27206692038918144 :=
  (least (p:=5303) (by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H : ∀ i:Fin 74, 2 ≤ i.val → ¬ i.val ∣ 5303 := by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h) (by decide) (by decide) (by decide)).1

theorem width31854 : IsLeast {M | SetPeriod 31854 M} 27268292076650496 :=
  (least (p:=5309) (by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H : ∀ i:Fin 74, 2 ≤ i.val → ¬ i.val ∣ 5309 := by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h) (by decide) (by decide) (by decide)).1

theorem width31938 : IsLeast {M | SetPeriod 31938 M} 27412296386494464 :=
  (least (p:=5323) (by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have H : ∀ i:Fin 74, 2 ≤ i.val → ¬ i.val ∣ 5323 := by decide
    intro m h l
    exact H ⟨m,lt_of_le_of_lt l (Nat.sqrt_lt.mpr (by decide))⟩ h) (by decide) (by decide) (by decide)).1


theorem width2874 : exactFormula 2874=1541491098624 ∨ exactFormula 2874=3082982197248 :=
  sharp_choices (p:=479) (by decide) (by decide) (by decide)

theorem wider : ¬Mosaic.tight 5303 ∧ ¬Mosaic.tight 5309 ∧ ¬Mosaic.tight 5323 ∧ ¬Mosaic.tight 479 := by decide

theorem includes (p:ℕ) (H:Mosaic.tight p) : tight p:=Or.inl H

#print axioms includes
#print axioms sharp_heights
#print axioms sharp_peak
#print axioms least
#print axioms width31818
#print axioms width31854
#print axioms width31938
#print axioms width2874
end Torus.Duplex.Ridge.Lock
