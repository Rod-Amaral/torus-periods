import TorusRepeatSlice
import TorusPowerLabels

/-! Division of coordinates in a repeated family. -/
namespace Torus.Repeat
open Tall
variable {q a p n w : ℕ} {ι : Type}

def divide (q : ℕ) (m : ℤ) (A : Point) : Point := (A.1/q,A.2/m)

theorem restore {m : ℤ} {A B C : Point}
    (bx : B.1 ≡ A.1 [ZMOD q]) (cx : C.1 ≡ A.1 [ZMOD q])
    (by' : B.2 ≡ A.2 [ZMOD m]) (cy : C.2 ≡ A.2 [ZMOD m])
    (hl : Line w n (divide q m A) (divide q m B) (divide q m C)) :
    Line (q*w) n A B C := by
  obtain ⟨i,j,u,v,hx,hy,hz,hw⟩ := hl
  have lift {r x y : ℤ} (h : x ≡ y [ZMOD r]) : x-y = r*(x/r-y/r) := by
    have d := Int.emod_add_mul_ediv x r
    rw [show x % r = y % r from h] at d
    linear_combination Int.emod_add_mul_ediv y r - d
  refine ⟨i,j,q*u,m*v,?_,?_,?_,?_⟩
  · rw [lift bx,mul_left_comm i,Int.natCast_mul]
    exact hx.mul_left'
  · rw [lift by',mul_left_comm i]
    exact hy.mul_left _
  · rw [lift cx,mul_left_comm j,Int.natCast_mul]
    exact hz.mul_left'
  · rw [lift cy,mul_left_comm j]
    exact hw.mul_left _

def Safe (p w n : ℕ) (V : Finset ι) (G : ι → XY p) {d : ℕ}
    (F : ι × Fin d → Point) : Prop :=
  ∀ i j l, i.1 ∈ V → j.1 ∈ V → l.1 ∈ V → i ≠ j → i ≠ l → j ≠ l →
    Line w n (F i) (F j) (F l) → det (G i.1) (G j.1) (G l.1) ≠ 0

theorem single_digit (hq : q.Prime) (V : Finset ι) (G : ι → XY p)
    (F : ι × Fin (q^a) → Point) (safe : Safe p (q*q^a) n V G F)
    (m : ℤ) (U : Finset ι) (sub : U ⊆ V) (big : 3 ≤ U.card)
    (hx : ∀ i j, i.1 ∈ U → j.1 ∈ U → (F i).1 ≡ (F j).1 [ZMOD q])
    (hy : ∀ i j, i.1 ∈ V → j.1 ∈ V → (F i).2 ≡ (F j).2 [ZMOD m])
    (i : ι) (hi : i ∈ U) (x y : Fin (q^a)) :
    (F (i,y)).2 / m ≡ (F (i,x)).2 / m [ZMOD q] := by
  classical
  by_cases ha : 0 < a
  case neg =>
    have eq : y = x := Fin.ext (by
      have h := x.isLt
      have h' := y.isLt
      have : q^a = 1 := by rw [Nat.eq_zero_of_le_zero (Nat.not_lt.mp ha),pow_zero]
      omega)
    rw [eq]
  let e := (Finset.equivFin U).symm
  let rep (x : Fin U.card × Fin (q^a)) := ((e x.1).val,x.2)
  have inj : Function.Injective rep := by
    intro x y he
    have eq := Prod.mk.inj he
    exact Prod.ext (e.injective (Subtype.ext eq.1)) eq.2
  let f (x) := divide q m (F (rep x))
  have ok : Separate (q^a) n f := by
    intro r s t rs rt st line
    have hm (x) : (rep x).1 ∈ U := (e x.1).property
    have hv (x) := sub (hm x)
    have h := safe _ _ _ (hv r) (hv s) (hv t) (inj.ne rs) (inj.ne rt) (inj.ne st)
      (restore (hx _ _ (hm s) (hm r)) (hx _ _ (hm t) (hm r))
        (hy _ _ (hv s) (hv r)) (hy _ _ (hv t) (hv r)) line)
    simp only [rep] at h
    refine ⟨?_,?_,?_⟩ <;> intro he <;> apply h <;> rw [he] <;> simp [det]
    ring
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have hd := common_digit hq ha big ok j x y
  simpa only [f,divide,rep,hj] using hd

end Torus.Repeat
