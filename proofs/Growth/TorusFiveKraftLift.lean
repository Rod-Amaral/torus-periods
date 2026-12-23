import TorusFiveKraftLaw
namespace Torus.Pencil.Coding
open Finset Torus.Tree Torus.Square
variable {p a n A N : ℕ} [Fact p.Prime] {z Z : ℕ → ℤ}

variable {x y d t:ℕ} {r:ZMod p}

theorem order_exists (hx:x<p^a) (hy:y<p^a) (ne:x≠y):
    ∃j<a,Exact p j ((y:ℤ)-x):=by
  by_contra! h
  have E (i:ℕ) (l:i≤a) : (p:ℤ)^i∣(y:ℤ)-x:=by
    induction i with
    | zero=>simp
    | succ i ih=>exact Classical.byContradiction (fun g=>h i l ⟨ih (by omega),g⟩)
  have V:=residue_size (p:=p) (a:=a) le_rfl x
  rw [tsub_self,pow_zero] at V
  exact ne (card_le_one.mp V.le x (mem_filter.mpr ⟨mem_range.mpr hx,by simp⟩)
    y (mem_filter.mpr ⟨mem_range.mpr hy,E a le_rfl⟩))

theorem in_direction (hx:x<p^a) (hy:y<p^a)
    (Q:partner p a d (put r t) z x y):0<load a d r z x:=by
  obtain ⟨j,L,X⟩:=order_exists hx hy Q.1
  obtain ⟨u,U⟩:=X.1
  have H:matchAt p d j r ((y:ℤ)-x) (z y-z x):=by
    apply Int.ModEq.trans (Q.2.of_dvd (pow_dvd_pow _ (show j+1+d≤a+d by omega)))
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((t:ℤ)*u),?_⟩
    rw [put,Nat.cast_add,Nat.cast_mul,U,pow_add,pow_succ]
    ring
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun v:ℕ=>wt a d r ((v:ℤ)-x) (z v-z x))
     (fun _ _=>Nat.zero_le _) (mem_range.mpr hy))
  rw [wt_exact _ _ L X,ite_eq_left H]
  exact Nat.pow_pos (prime p).pos

theorem all_lifts (h:Feasible p (a+1) n z) (hx:x<p^(a+1)) (nr:r≠0)
    (E:load (a+1) d r z x=p^a) (ht:t<p^a):
    ∃y<p^(a+1),partner p (a+1) d (put r t) z x y:=by
  let V (t:ℕ):=∑ y∈range (p^(a+1)),if partner p (a+1) d (put r t) z x y then 1 else 0
  have R:load (a+1) d r z x≤∑l∈range (p^a),V l:=by
    unfold V
    rw [sum_comm]
    exact sum_le_sum (fun y hy=>charged hx (mem_range.mp hy) d r z)
  have B:∀i∈range (p^a),V i≤1:=fun i _=>unique (t:=put r i) h.free hx (by rwa [put_cast])
  by_contra! H
  have D:V t=0:=sum_eq_zero (fun y Y=>ite_eq_right (H _ (mem_range.mp Y)))
  have S:=sum_lt_sum B ⟨t,mem_range.mpr ht,show V t<1 by omega⟩
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at S
  omega

#print axioms in_direction
#print axioms all_lifts

end Torus.Pencil.Coding
