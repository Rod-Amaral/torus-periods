import TorusFiveArborTallPatch
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι} {S : Finset ι}
variable {f : ι → Point}

variable {A B : Point}

def same (p j : ℕ) (A B : Point) : Prop :=
  (p:ℤ)^j ∣ B.1-A.1 ∧ (p:ℤ)^j ∣ B.2-A.2

noncomputable def hit (p j : ℕ) (A B : Point) : ℕ :=
  if same p j A B then 1 else 0

noncomputable def score (p a : ℕ) (A B : Point) : ℕ :=
  1 + ∑ j ∈ range a, (p-1)*p^j*hit p (j+1) A B

theorem same.mono (Q : same p j A B) (L : k ≤ j) : same p k A B :=
  ⟨(pow_dvd_pow _ L).trans Q.1,(pow_dvd_pow _ L).trans Q.2⟩

theorem score_eq (P : 0 < p) (L : j ≤ a) (Q : same p j A B)
    (R : j = a ∨ ¬ same p (j+1) A B) : score p a A B = p^j := by
  induction a generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [score,this]
  | succ a ih =>
    rw [score,sum_range_succ,←add_assoc,←score]
    by_cases J : j = a+1
    · subst j
      rw [ih le_rfl (Q.mono (Nat.le_succ a)) (Or.inl rfl), hit,ite_eq_left Q,mul_one,
        ←one_add_mul, show 1+(p-1)=p by omega,pow_succ']
    · have R' := R.resolve_left J
      have W : ¬ same p (a+1) A B := fun T => R' (T.mono (by omega))
      rw [hit,ite_eq_right W,mul_zero,add_zero]
      exact ih (by omega) Q (Or.inr R')

theorem pay (P : p.Prime) (X : ¬ (p:ℤ)^a ∣ B.1-A.1) :
    score p a A B ≤ both p a h A B := by
  obtain ⟨l,L,T⟩ := Torus.Chain.order_below X
  by_cases D : (p:ℤ)^l ∣ B.2-A.2
  · rw [score_eq P.pos L.le ⟨T.1,D⟩ (Or.inr (fun V => T.2 V.1))]
    by_cases K : (p:ℤ)^(l+1) ∣ B.2-A.2
    · exact (charge P L (A:=A) (B:=B) (h:=h) ⟨T.1,T.2,K⟩).trans (Nat.le_add_left _ _)
    rw [both,lower P L T.1 D K]
    exact Nat.le_add_right _ _
  obtain ⟨j,J,U⟩ := Torus.Chain.order_below D
  have E := (pow_dvd_pow (p:ℤ) J.le).trans T.1
  rw [score_eq P.pos (J.trans L).le ⟨E,U.1⟩ (Or.inr (fun V => U.2 V.2)),
    both,lower P (J.trans L) E U.1 U.2]
  exact Nat.le_add_right _ _

def bound (p a h : ℕ) := p^a + (p^a + (h*(p^a-p^(a-1)) + p^(a-1)))

theorem upper_fin (P : p.Prime) (M : 0<a) {g : Fin k → Point}
    (C : Cap (p^a) (p^(a+h)) g)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^a ∣ (g j).1-(g i).1) (i : Fin k) :
    ∑ j, score p a (g i) (g j) ≤ bound p a h := by
  rw [←sum_erase_add _ _ (mem_univ i),add_comm,
    score_eq P.pos (le_refl a) (by simp [same]) (Or.inl rfl)]
  refine Nat.add_le_add_left ?_ _
  refine (sum_le_sum (g:=fun j => both p a h (g i) (g j))
    (fun j J => pay P (X i j (mem_erase.mp J).1.symm))).trans ?_
  simp only [both,sum_add_distrib]
  exact Nat.add_le_add (capacity C _ (notMem_erase i univ))
    (Torus.PrimeBudget.limit P M C _ (notMem_erase i univ))

theorem upper (P : p.Prime) (M : 0<a) (C : Cap (p^a) (p^(a+h)) f)
    (X : ∀ i j, i ≠ j → ¬ (p:ℤ)^a ∣ (f j).1-(f i).1)
    (U : u ∈ S) : ∑ v ∈ S, score p a (f u) (f v) ≤ bound p a h := by
  let e := (equivFin S).symm
  let w := fun i : Fin S.card => (e i).val
  have I : Function.Injective w := fun _ _ H => e.injective (Subtype.ext H)
  have V : Cap (p^a) (p^(a+h)) (f ∘ w) :=
    fun i j l ij il jl => C _ _ _ (I.ne ij) (I.ne il) (I.ne jl)
  let i := e.symm ⟨u,U⟩
  have W : w i = u := by simp [w,i]
  have Q := upper_fin P M V (fun _ _ Y => X _ _ (I.ne Y)) i
  simp only [Function.comp_apply,W] at Q
  rw [←sum_attach]
  exact le_trans (le_of_eq (Equiv.sum_comp e (fun v => score p a (f u) (f v.val))).symm) Q

end Torus.Chain.Canopy.Energy
