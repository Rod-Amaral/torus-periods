import TorusFivePartial
import TorusFiveAgree

/-! Any subset of a row with a shared digit prefix is a partial graph
    excluding every direction arriving from beyond the row. -/
namespace Torus.Five.Profile
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {S E : Finset K}

structure Slice (T : Data) (d : ℕ) (S : Finset K) where
  le : d ≤ 3
  idx : K → I
  inj : Function.Injective idx
  Z : K → ℤ
  dx : ∀ i j, ((idx j).val:ℤ)-(idx i).val = 25*(rep j-rep i)
  dy : ∀ i ∈ S, ∀ j ∈ S, ((T (idx j)).val:ℤ)-(T (idx i)).val = 5^(d+2)*(Z j-Z i)

namespace Slice
variable (G : Slice T d S)
def val (i : K) : K := G.Z i

theorem hit {i j : K} (hi : i ∈ S) (hj : j ∈ S) {s : K} {t : I}
    (te : (t.val:K) = s) (e : G.val j - G.val i = s*(j-i)) :
    fits 5 3 d t.val (((G.idx j).val:ℤ)-(G.idx i).val)
      (((T (G.idx j)).val:ℤ)-(T (G.idx i)).val) := by
  have m : G.Z j-G.Z i ≡ (t.val:ℤ)*(rep j-rep i) [ZMOD ((5:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
      cast_rep,cast_rep,te]
    exact e
  rw [fits,G.dx,G.dy _ hi _ hj]
  norm_num only [Nat.cast_ofNat]
  rw [show 3+d = d+2+1 by omega,pow_succ _ (d+2),
    show (5:ℤ)^d*t.val*(25*(rep j-rep i)) = 5^(d+2)*((t.val:ℤ)*(rep j-rep i)) by ring]
  exact Int.ModEq.mul_left' m

theorem avoids (ht : Valid T) {i j : K} (hi : i ∈ S) (hj : j ∈ S)
    (ij : i ≠ j) {s : K} (ok : s ≠ 0 ∨ d=3) (out : Outside T (G.idx i) d s) :
    G.val j-G.val i ≠ s*(j-i) := by
  obtain ⟨x,t,hx,he,hf⟩ := out
  have ix : G.idx i ≠ x := by rintro rfl;exact hx (by simp)
  have jx : G.idx j ≠ x := by rintro rfl;exact hx ⟨_,G.dx _ _⟩
  have nd : ¬ 5 ∣ t.val ∨ d=3 := ok.imp_left (fun sn h =>
    sn (he.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h)))
  intro e
  exact ht.2 (G.idx i) (G.idx j) x (G.inj.ne ij) ix jx ⟨d,Nat.lt_succ_iff.mpr G.le⟩
    t nd (G.hit hi hj he e) hf

theorem separate (ht : Valid T) {i j k : K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) {s : K} (ok : s ≠ 0 ∨ d=3)
    (a : G.val j-G.val i = s*(j-i)) (b : G.val k-G.val i = s*(k-i)) : j=k := by
  let t : I := ⟨s.val,lt_of_lt_of_le (ZMod.val_lt s) (by decide : 5 ≤ 5^3)⟩
  have he : (t.val:K)=s := ZMod.natCast_zmod_val s
  have nd : ¬ 5 ∣ t.val ∨ d=3 := ok.imp_left (fun sn h =>
    sn (he.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h)))
  by_contra jk
  exact ht.2 (G.idx i) (G.idx j) (G.idx k) (G.inj.ne ij) (G.inj.ne ik) (G.inj.ne jk)
    ⟨d,Nat.lt_succ_iff.mpr G.le⟩ t nd (G.hit hi hj he a) (G.hit hi hk he b)

theorem partial_graph (ht : Valid T) (nz : 0 ∉ E)
    (out : ∀ i ∈ S, ∀ s ∈ E, Outside T (G.idx i) d s) : Partial S E G.val := by
  refine ⟨nz,fun i hi j hj ij s hs =>
    G.avoids ht hi hj ij (Or.inl (by rintro rfl;exact nz hs)) (out i hi s hs),?_⟩
  intro i hi j hj k hk ji ki e
  have nj : j ≠ i := fun eq => ji (congrArg G.val eq)
  have nk : k ≠ i := fun eq => ki (congrArg G.val eq)
  let s := (G.val j-G.val i)/(j-i)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr ji) (sub_ne_zero.mpr nj)
  have sk : s=(G.val k-G.val i)/(k-i) :=
    (div_eq_div_iff (sub_ne_zero.mpr nj) (sub_ne_zero.mpr nk)).mpr e
  exact G.separate ht hi hj hk nj.symm nk.symm (Or.inl sn)
    (div_mul_cancel₀ _ (sub_ne_zero.mpr nj)).symm
    (by rw [sk,div_mul_cancel₀ _ (sub_ne_zero.mpr nk)])

#print axioms partial_graph
end Slice
end Torus.Five.Profile
