import TorusFiveArborPlusGrid
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "P" => ZMod p
variable {S:Finset (XY p)}

omit [Fact p.Prime] in
theorem vertical_stripe (z:ZMod r) (i j l:stripe f z) :
    Line r s (f i) (f j) (f l) := by
  have eq (w:stripe f z) : (f w).1 ≡ (f i).1 [ZMOD r] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((mem_part.mp w.2).2.trans (mem_part.mp i.2).2.symm)
  exact ⟨(f j).2-(f i).2,(f l).2-(f i).2,0,1,by simpa using (eq j).sub_right (f i).1,
    by simp,by simpa using (eq l).sub_right (f i).1,by simp⟩

omit [Fact p.Prime] in
theorem Multi.restrict (h:Multi (r*q) (s*n) p d f) (C:(r*s).Coprime (q*n)) (z:ZMod r):
    Cap (q*p) (n*p) (fun i:stripe f z => f i) := by
  have H := h.co.of_dvd (Nat.mul_dvd_mul (dvd_mul_right r q) (dvd_mul_right s n)) (dvd_refl _)
  have D:(r*s).Coprime (q*p*(n*p)):=by
    rw [mul_mul_mul_comm]
    exact C.mul_right H
  intro i j l ij il jl L
  apply h.cap _ _ _ (Subtype.val_injective.ne ij) (Subtype.val_injective.ne il) (Subtype.val_injective.ne jl)
  rw [mul_assoc,mul_assoc,Torus.split D]
  exact ⟨vertical_stripe z i j l,L⟩

theorem Multi.stripe_le [NeZero q] (h:Multi (r*q) (s*n) p d f)
    (C:(r*s).Coprime (q*n)) (z:ZMod r): (stripe f z).card≤q*(p+1):=by
  let g := fun i:stripe f z => f i
  have H := h.co.of_dvd (Nat.mul_dvd_mul (dvd_mul_left q r) (dvd_mul_left n s)) (dvd_refl _)
  have u (c:ZMod q) : (part univ (base q g) c).card ≤ p+1 := by
    refine (plane_slice H (Tree.prime p) (plane_upper _ (Tree.prime p) h.odd)
      g (h.restrict C z) (stripe g c) ?_).1
    intro i hi j hj l hl
    exact vertical_stripe c ⟨i,hi⟩ ⟨j,hj⟩ ⟨l,hl⟩
  have e:=sum_le_card_nsmul univ (fun c:ZMod q => (part univ (base q g) c).card) (p+1) (fun c _ => u c)
  rw [total,card_univ,Fintype.card_coe,card_univ,ZMod.card,smul_eq_mul] at e
  exact e

theorem Multi.subgrid [Fact q.Prime] [NeZero r] (h:Multi (r*q) (s*q^k) p d f)
    (C:(r*s).Coprime (q*q^k)) (lt:q<p) (z:ZMod r) :
    Grid q p k d (fun i:stripe f z => f i) := by
  refine ⟨lt,h.restrict C z,?_,h.enough⟩
  rw [Fintype.card_coe]
  have H:=h.size
  rw [mul_assoc] at H
  have T:= lost_multi (p:=q*(p+1)-1) (d:=d) univ (base r f)
    (by rw [Nat.sub_add_cancel (show 0<q*(p+1) from Nat.mul_pos (Tree.prime q).pos (Nat.succ_pos p)),card_univ];exact H)
    (by rw [Nat.sub_add_cancel (show 0<q*(p+1) from Nat.mul_pos (Tree.prime q).pos (Nat.succ_pos p))];exact h.stripe_le C) z
  rw [Nat.sub_add_cancel (show 0<q*(p+1) from Nat.mul_pos (Tree.prime q).pos (Nat.succ_pos p))] at T
  exact T
end Torus.Near
