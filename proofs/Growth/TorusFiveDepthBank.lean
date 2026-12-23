import TorusFiveDepthCore
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem seven (h:Feasible 3 (a+4) (2*a+9) z) (hx:x<3^(a+4))
    (nr:r≠0) (v:load (a+4) 0 r z x=0) (hd:2≤d) (le:d≤a+3) (ns:d=a+3 ∨ s≠0)
    (nt:t≠0) (apart:d=2→t≠s) :
    2*3^(a+3) + freePart a z x (d+1,s) + (3^(a+3)-load (a+4) 3 t z x) ≤ load (a+4) 1 (1:T) z x + load (a+4) 1 (2:T) z x +
      load (a+4) 2 (1:T) z x + load (a+4) 2 (2:T) z x := by
  let S:Finset (ℕ×T):={(0,r),(1,1),(1,2),(2,1),(2,2),(3,t),(d+1,s)}
  have sub:S⊆Allowed 3 (a+4+1):=by
    simp only [S,insert_subset_iff,singleton_subset_iff,allowed_iff]
    exact ⟨⟨by omega,.inl nr⟩,⟨by omega,.inl (by decide)⟩,⟨by omega,.inl (by decide)⟩,
      ⟨by omega,.inl (by decide)⟩,⟨by omega,.inl (by decide)⟩,
      ⟨by omega,.inl nt⟩,by omega,ns.symm.imp_right (by omega)⟩
  have P:=(sum_le_sum_of_subset_of_nonneg (f:=freePart a z x) sub
    (fun _ _ _=>Nat.zero_le _)).trans (totalBound (a:=a) h hx)
  have nd:2≠d+1:=by omega
  have n1:d≠0:=by omega
  have nv:(1:T)≠2:=by decide
  have U:(3,t)≠(d+1,s):=fun w=>apart (by have:=congrArg Prod.fst w;dsimp at this;omega) (congrArg Prod.snd w)
  unfold S at P
  rw [sum_insert (by simp),sum_insert (by simp [n1,nv]),sum_insert (by simp [n1]),
    sum_insert (by simp [nd,nv]),sum_insert (by simp [nd]),sum_insert (by rw [mem_singleton];exact U),sum_singleton] at P
  dsimp only [freePart] at P ⊢
  rw [pow_succ' 3 (a+3)] at P
  omega

theorem clear_cross (h:Feasible 3 (a+4) (2*(a+4)+1) z) (act:Active (root 3 z))
    (li:l≠i) (eq:root 3 z l=root 3 z i)
    (A:Prefix 3 (a+3) d (child z i)) (B:Prefix 3 (a+3) d (child z l))
    (hd:0<d) (hx:x<3^(a+3)) (nr:r≠0) : cross (a+3) d r z i x=0 := by
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨ti,w⟩
  obtain ⟨v,u⟩:=match_fixed nr ti w
  have g:root 3 z t=root 3 z i:=by
    rw [←residue h.lip t y,←residue h.lip i x,ZMod.intCast_eq_intCast_iff]
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp ((show (3:ℤ)∣(3:ℤ)^d from
      dvd_pow_self _ hd.ne').trans v))
  have C:t=l:=by
    by_contra tl
    have d (k:T):root 3 z k=root 3 z i:=by
      have m:=mem_univ k
      rw [three t l i tl ti li] at m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact g
      · exact eq
      rfl
    obtain ⟨a,b,c⟩:=act
    exact c ((d a).trans (d b).symm)
  subst t
  have E:=h.critical_match (a:=a+2) (by omega) (by decide) A B li eq
  have pos:0<3^(a+3):=by positivity
  exact u (Int.modEq_iff_dvd.mp ((A.mod_put h.lip hx pos).trans
    (E.trans (B.mod_put h.lip pos (mem_range.mp hy)))))

#print axioms seven
#print axioms clear_cross

end Torus.Pencil.Trio.Deeper
