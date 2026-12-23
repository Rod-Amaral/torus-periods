import TorusFiveArborCanopyMany
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

def colors (p t:ℕ) (z:ℕ→ℤ) (x:ℕ):ZMod p := ((z x/(p:ℤ)^t:ℤ):ZMod p)

def clan (m t:ℕ) (z:ℕ→ℤ) (c:ZMod p) :=
  (range (p^m)).filter fun x=>colors p t z x=c

theorem group (K:Prefix p m t z) (c:ZMod p) :
    Together p (t+1) z (clan m t z c) := by
  intro x X y Y
  obtain ⟨A,U⟩:=mem_filter.mp X
  obtain ⟨B,V⟩:=mem_filter.mp Y
  obtain ⟨h,E⟩:=K x (mem_range.mp A) y (mem_range.mp B)
  have P:z y=z x+(p:ℤ)^t*h:=by linear_combination E
  have Q:=V.trans U.symm
  have Z: (p:ℤ)^t≠0:=pow_ne_zero t (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  unfold colors at Q
  rw [P,Int.add_mul_ediv_left _ _ Z,Int.cast_add,add_eq_left,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at Q
  rw [E,pow_succ]
  exact mul_dvd_mul_left _ Q

theorem many (H:Feasible p (a+1) n z) (Q:Short p (a+1) (t+2) z)
    (K:Prefix p (a+1) t z) :
    a*p≤((range (p^(a+1))).image (colors p t z)).card*(p-2+a) := by
  apply number H (g:=clan (a+1) t z) (fun _ _=>filter_subset _ _)
    (fun _ _=>safe Q (filter_subset _ _)) (fun _ _=>group K _)
  intro x X
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ X,mem_filter.mpr ⟨X,rfl⟩⟩

theorem three (O:2<p) (A:2≤m) (H:Feasible p m n z) (Q:Short p m (t+2) z)
    (K:Prefix p m t z) (c e:ZMod p) : ∃x<p^m, colors p t z x≠c ∧ colors p t z x≠e := by
  by_cases D:m=2
  · subst m
    have B:Panel.Window p n t z:=⟨O,H,Q,fun i x j y=>K _ (Panel.small i x) _ (Panel.small j y)⟩
    obtain ⟨i,x,V⟩:=B.more c e
    exact ⟨_,Panel.small i x,V⟩
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  have F (b:ZMod p): 2*(clan (a+1) t z b).card < p^(a+1) :=
    half O (by omega) H (filter_subset _ _) (safe Q (filter_subset _ _)) (group K b)
  by_contra! L
  have V:range (p^(a+1))⊆clan (a+1) t z c ∪ clan (a+1) t z e:=by
    intro x X
    by_cases U:colors p t z x=c
    · exact mem_union_left _ (mem_filter.mpr ⟨X,U⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨X,L x (mem_range.mp X) U⟩)
  have R:=(card_le_card V).trans (card_union_le _ _)
  rw [card_range] at R
  have:=F c
  have:=F e
  omega

end Torus.Chain.Canopy
