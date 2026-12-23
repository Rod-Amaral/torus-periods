import TorusFiveUniversalLabels

namespace Torus.Ovals
open Tall Repeat
variable {m n p q r s a b : ℕ}

theorem Labels.mono {t u : ℕ} (h : Labels m n t) (le : u≤t) : Labels m n u := by
  obtain ⟨f,sep⟩ := h
  let g (i : Fin u × Fin m) : Fin t × Fin m := (Fin.castLE le i.1,i.2)
  have ig : Function.Injective g := by
    intro i j e
    have h := Prod.mk.inj e
    exact Prod.ext (Fin.ext (congrArg (@Fin.val t) h.1)) h.2
  refine ⟨fun i => f (g i),?_⟩
  intro i j k ij ik jk L
  obtain ⟨a,b,c⟩ := sep _ _ _ (ig.ne ij) (ig.ne ik) (ig.ne jk) L
  exact ⟨fun e => a (congrArg (Fin.castLE le) e),fun e => b (congrArg (Fin.castLE le) e),
    fun e => c (congrArg (Fin.castLE le) e)⟩

theorem Labels.product (labels : Labels m n (tau r s)) (hr : 0<r) (hs : 0<s)
    (hm : 0<m) (hn : 0<n) (hc : (r*s).Coprime (m*n)) :
    tau (r*m) (s*n) = m * tau r s := by
  apply le_antisymm
  · obtain ⟨t, hcap, hle⟩ :=
      upper hr hs hm hn hc (tau_spec (Nat.mul_pos hr hm) (Nat.mul_pos hs hn))
    exact hle.trans (Nat.mul_le_mul_left _ (le_tau hr hcap))
  · obtain ⟨g, hg⟩ := tau_spec hr hs
    obtain ⟨f, hf⟩ := labels
    let e := (Fintype.equivFinOfCardEq (α := Fin (tau r s) × Fin m)
      (n := m * tau r s) (by simp [Nat.mul_comm])).symm
    have lift (i : Fin (m * tau r s)) := glue hc (g (e i).1) (f (e i))
    let F (i) := Classical.choose (lift i)
    apply le_tau (Nat.mul_pos hr hm)
    refine ⟨F, ?_⟩
    intro i j k hij hik hjk hl
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := Classical.choose_spec (lift i)
    obtain ⟨hj₁, hj₂, hj₃, hj₄⟩ := Classical.choose_spec (lift j)
    obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := Classical.choose_spec (lift k)
    obtain ⟨h₁, h₂⟩ := (split hc _ _ _).mp hl
    obtain ⟨hij', hik', hjk'⟩ :=
      hf _ _ _ (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
        (line_congr hi₃ hi₄ hj₃ hj₄ hk₃ hk₄ h₂)
    exact hg _ _ _ hij' hik' hjk' (line_congr hi₁ hi₂ hj₁ hj₂ hk₁ hk₂ h₁)


def Universal (m n t : ℕ) :=
  ∀ r s : ℕ, 0<r → 0<s → (m*n).Coprime (r*s) → tau r s ≤ t →
    tau (m*r) (n*s) = m * tau r s

theorem Labels.universal {t : ℕ} (h : Labels m n t) (hm : 0<m) (hn : 0<n) :
    Universal m n t := by
  intro r s hr hs co size
  rw [Nat.mul_comm m r,Nat.mul_comm n s]
  exact (h.mono size).product hr hs hm hn co.symm

theorem plane_test (hp : p.Prime) (odd : 2<p) (hm : 0<m) (hn : 0<n)
    (large : ∀ q ∈ m.primeFactors, Linear.Range q p)
    (co : (m*n).Coprime (p*p)) :
    tau (m*p) (n*p) = m*(p+1) ↔ Universal m n (p+1) := by
  refine ⟨fun h => (labels_of_plane hp odd hm hn large co h).universal hm hn,?_⟩
  intro h
  have eq := h p p hp.pos hp.pos co (plane p hp odd).le
  rwa [plane p hp odd] at eq

theorem plane_iff_labels (hp : p.Prime) (odd : 2<p) (hm : 0<m) (hn : 0<n)
    (large : ∀ q ∈ m.primeFactors, Linear.Range q p)
    (co : (m*n).Coprime (p*p)) :
    tau (m*p) (n*p) = m*(p+1) ↔ Labels m n (p+1) :=
  ⟨labels_of_plane hp odd hm hn large co,fun h => (plane_test hp odd hm hn large co).mpr
    (h.universal hm hn)⟩

#print axioms Labels.product
#print axioms plane_test
#print axioms plane_iff_labels
end Torus.Ovals
