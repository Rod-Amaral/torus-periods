import TorusFiveArborOrbitRayForestRun
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

variable {t l:ℕ}

def Clean (G:Route α h) (m:ℕ):Prop:=
  ∀x,∃I:Finset (Fin h),h≤I.card+2 ∧ tree G m x I

def extra (G:Route α h) (n r:ℕ) (x:α) (f:Sample α h t):Prop:=
  blank G n f x ∧ r+2≤(univ.filter (fun i=>blank G n f (G.go i x))).card

def bigSet (I:Finset (Fin h)) (r:ℕ):Finset (Finset (Fin h)):=I.powerset.filter (fun J=>r≤J.card)

theorem big_size (I:Finset (Fin h)) (r:ℕ):(bigSet I r).card≤2^h:=by
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (by simpa using card_le_univ I)

theorem too_many (L:h≤I.card+2) (f:Sample α h t) (E:extra G n r x f):
    ∃J∈bigSet I r,fails G n x J f:=by
  let V:=univ.filter (fun i=>blank G n f (G.go i x))
  have A:V.card+I.card=(V∪I).card+(V∩I).card:=by
    rw [add_comm (V∪I).card,card_inter_add_card_union]
  have B:(V∪I).card≤h:=by simpa using card_le_univ (V∪I)
  have D:r+2≤V.card:=E.2
  exact ⟨V∩I,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,by omega⟩,
    E.1,fun i J=>(mem_filter.mp (mem_inter.mp J).1).2⟩


variable [DecidableEq α] [Fintype α] [NeZero h]

theorem Rate.bad (Z:Rate h b a t) (X:Clean G (steps (b+1)+1)) (B:h+l≤t*r) (x:α):
    chance (extra (t:=a*t) G (steps (b+1)) r x)≤1/(2:ℚ)^l:=by
  obtain ⟨I,K,L⟩:=X x
  have E (J) (D:J∈bigSet I r):
      chance (fails (t:=a*t) G (steps (b+1)) x J)≤1/(2:ℚ)^(h+l):=by
    obtain ⟨P,U⟩:=mem_filter.mp D
    exact Z.failure (tree_subset L (mem_powerset.mp P)) (B.trans (Nat.mul_le_mul_left _ U))
  apply (chance_mono (too_many (G:=G) (x:=x) (r:=r) K)).trans
  apply (chance_sum _ (fun J=>fails (t:=a*t) G (steps (b+1)) x J)).trans
  apply (sum_le_sum E).trans
  rw [sum_const,nsmul_eq_mul]
  have W:((bigSet I r).card:ℚ)≤2^h:=by exact_mod_cast big_size I r
  apply (mul_le_mul_of_nonneg_right W (by positivity:0≤1/(2:ℚ)^(h+l))).trans
  apply le_of_eq
  rw [pow_add]
  field_simp

end
end Torus.Duplex.Forest
