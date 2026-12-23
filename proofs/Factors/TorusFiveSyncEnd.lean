import TorusFiveSyncLimit
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}

theorem CanCut.binary_end (h:Feasible 2 1 (n+(s+1)) z) (v:CanCut 2 0 (s+1) z)
    (hx:x<2^1) : 1≤load 1 s (0:ZMod 2) z x := by
  obtain ⟨w,_,e⟩ := v.strip (n:=n) h
  have cmp (y:ℕ) (hy:y<2^1) : matchAt 2 s 0 0 ((y:ℤ)-x) (z y-z x) := by
    simp only [matchAt,ZMod.val_zero,Int.natCast_zero,mul_zero,zero_mul,Int.modEq_iff_dvd,
      zero_sub,dvd_neg,show 0+1+s=s+1 by omega,e x hx y hy,dvd_mul_right]
  let y:=1-x
  have hy : y<2^1 := by unfold y;omega
  have d : Exact 2 0 ((y:ℤ)-x) := by
    unfold Exact y
    norm_num
    omega
  apply le_trans _ (single_le_sum (f:=fun i:ℕ => wt 1 s (0:ZMod 2) ((i:ℤ)-x) (z i-z x))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hy))
  rw [wt_exact _ _ (by decide:0<1) d,ite_eq_left (cmp y hy),pow_zero]

theorem Distributed.binary_end (g:Distributed 2 0 (s+1) t z)
    (h:Feasible 2 (1+t) (n+(s+1)+t) z) (hx:x<2^(1+t)) :
    2^t≤load (1+t) s (0:ZMod 2) z x := by
  induction t generalizing z x with
  | zero => rw [Distributed] at g;exact CanCut.binary_end (n:=n) (s:=s) h g hx
  | succ t ih =>
    rw [Distributed] at g
    obtain ⟨i,y,hy,rfl⟩ := breakdown hx
    rw [pow_succ',←Nat.add_assoc 1 t 1,load_step h.lip]
    have := ih (g i) (h.restrict i) hy
    omega

theorem Tint.binary_cross (v:Tint 2 (a+1) s z f) (hx:x<2^a) (hy:y<2^a)
    (ne:l≠i) (eq:f (put i x)=f (put l y)) :
    0<cross a s (0:ZMod 2) z i x := by
  have g : matchAt 2 s 0 0 ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)) := by
    simp only [matchAt,ZMod.val_zero,Int.natCast_zero,mul_zero,zero_mul,Int.modEq_iff_dvd,
      zero_sub,dvd_neg,show 0+1+s=s+1 by omega]
    exact (v.diff (put_lt i hx) (put_lt l hy)).mp eq
  unfold cross
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
  apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hy))
  rw [ite_eq_left ⟨ne,g⟩];decide

theorem EvenSplit.at_end (E:EvenSplit 2 0 (t+1+1) f)
    (v:Tint 2 (1+t+1+1) (t+1) z f)
    (h:Feasible 2 (1+t+1+1) (2*(1+t+1+1)-1) z) : False := by
  have g : Distributed 2 0 (t+1+1) (t+1+1) z :=
    E.distribute v h (by intro A _ j hj e;omega)
  obtain ⟨A,large⟩ := most_color (1+t+1) f
  obtain ⟨y,hy⟩ := card_pos.mp ((Nat.pow_pos (by decide:0<2)).trans_le large)
  obtain ⟨mem,eq⟩ := mem_filter.mp hy
  obtain ⟨i,x,hx,rfl⟩ := breakdown (mem_range.mp mem)
  rw [EvenSplit] at E
  have m := E.2 i
  rw [EvenSplit] at m
  rw [Distributed] at g
  obtain ⟨l,ne,y,hy,ey⟩ := other_copy m.1 large
  have pos := v.binary_cross hx hy ne (eq.trans ey.symm)
  have lim := top_limit (d:=t+1) h.free (by omega) (put_lt i hx) 0
  rw [load_step h.lip] at lim
  rw [show 2*(1+t+1+1)-1=1+(t+1+1)+(t+1)+1 by omega] at h
  have d := (g i).binary_end (h.restrict i) hx
  rw [show 1+t+1=1+(t+1) by omega] at lim pos
  rw [pow_add _ 1,pow_one] at lim
  omega

#print axioms EvenSplit.at_end
end Torus.Pencil
