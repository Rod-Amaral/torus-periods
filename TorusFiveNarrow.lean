import TorusFiveIdentical

/-! A triple with at least one alternative value in every row sees
    at least three different nonzero inclinations. -/
namespace Torus.Five.Profile.Test
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def narrow (v i : K) (r : V) :=
  decide (r.a < 5) && (entries.all fun y =>
    y == 0 || y == i || y == v*i || r.get y == 0)

def thin (v i : K) := opts.filter (narrow v i)

def lost (v : K) :=
  (thin v 1).all fun a => (thin v 2).all fun b =>
    !(sparse 3 (a.get 1) (b.get 2) 0 0 && sparse 3 (a.get (v*1)) (b.get (v*2)) 0 0) ||
    ((thin v 3).all fun c =>
      !(sparse 3 (a.get 1) (b.get 2) (c.get 3) 0 &&
        sparse 3 (a.get (v*1)) (b.get (v*2)) (c.get (v*3)) 0) ||
      ((thin v 4).all fun d => ! test (one 3) a b c d))

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem lost_all : ∀ v : K, v ≠ 0 → lost v = true := by decide +kernel

theorem shrink {p q r s t : ℕ} (h : sparse p q r s t = true) :
    sparse p q r 0 0 = true ∧ sparse p q r s 0 = true := by
  simp only [sparse,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
  have z : pos 0 = 0 := rfl
  omega

theorem span {f : K → V} (h : Legal f) (zero : f 0 = one 3)
    {v : K} (vn : v ≠ 0) (n : ∀ i, i ≠ 0 → f i ∈ thin v i) : False := by
  have pass (s : K) (sn : s ≠ 0) :
      sparse 3 ((f 1).get (s*1)) ((f 2).get (s*2)) ((f 3).get (s*3)) ((f 4).get (s*4)) = true := by
    have g := sparse_line (h s sn 0) (u:=id) Function.injective_id
    simp only [id,mul_zero,zero_add,zero] at g
    exact g
  have u := shrink (pass 1 one_ne_zero)
  simp only [one_mul] at u
  have w := shrink (pass v vn)
  have p := lost_all v vn
  unfold lost at p
  have p2 := List.all_eq_true.mp (List.all_eq_true.mp p _ (n 1 (by decide))) _ (n 2 (by decide))
  simp only [u.1,w.1,Bool.and_self,Bool.not_true,Bool.false_or] at p2
  have p3 := List.all_eq_true.mp p2 _ (n 3 (by decide))
  simp only [u.2,w.2,Bool.and_self,Bool.not_true,Bool.false_or] at p3
  have p4 := List.all_eq_true.mp p3 _ (n 4 (by decide))
  have ok := run h
  rw [zero] at ok
  simp [ok] at p4

#print axioms span
end Torus.Five.Profile.Test
