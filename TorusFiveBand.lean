import TorusFiveSymmetry

/-! Twenty-five inputs with common first input digit and output prefix. -/
namespace Torus.Five.Profile
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ}

structure Band (T : Data) (n : ℕ) where
  le : n ≤ 2
  a : ℤ
  t : ℤ
  idx : K → K → I
  Z : K → K → ℤ
  loc : ∀ i k, ((idx i k).val:ℤ) = t+5*(rep i+5*rep k)
  code : ∀ i k, ((T (idx i k)).val:ℤ) = a+5^(n+2)*Z i k

namespace Band
variable (G : Band T n)

def val (i k : K) : K := G.Z i k

theorem inj (i : K) : Function.Injective (G.idx i) := by
  intro x y he
  have e : rep x=rep y := by
    have := G.loc i x
    rw [he,G.loc] at this
    omega
  simpa only [cast_rep] using congrArg (fun w : ℤ => (w:K)) e

theorem horiz (i k x : K) : ((G.idx i x).val:ℤ)-(G.idx i k).val = 25*(rep x-rep k) := by
  rw [G.loc,G.loc]
  ring

theorem vert (i k x : K) :
    ((T (G.idx i x)).val:ℤ)-(T (G.idx i k)).val = 5^(n+2)*(G.Z i x-G.Z i k) := by
  rw [G.code,G.code]
  ring

theorem hit (i k x s : K) (e : G.val i x-G.val i k = s*(x-k)) :
    fits 5 3 n s.val (((G.idx i x).val:ℤ)-(G.idx i k).val)
      (((T (G.idx i x)).val:ℤ)-(T (G.idx i k)).val) := by
  have m : G.Z i x-G.Z i k ≡ (s.val:ℤ)*(rep x-rep k) [ZMOD ((5:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
      cast_rep,cast_rep,ZMod.natCast_zmod_val]
    exact e
  rw [fits,G.horiz,G.vert]
  norm_num only [Nat.cast_ofNat]
  rw [show 3+n = n+2+1 by omega,pow_succ _ (n+2),
    show (5:ℤ)^n*s.val*(25*(rep x-rep k)) = 5^(n+2)*((s.val:ℤ)*(rep x-rep k)) by ring]
  exact Int.ModEq.mul_left' m

theorem clean (ht : Valid T) (i : K) : Clean (G.val i) := by
  intro k x y hx hy e
  have xk : x ≠ k := fun he => hx (congrArg (G.val i) he)
  have yk : y ≠ k := fun he => hy (congrArg (G.val i) he)
  let s := (G.val i x-G.val i k)/(x-k)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr xk)
  have sy : s = (G.val i y-G.val i k)/(y-k) :=
    (div_eq_div_iff (sub_ne_zero.mpr xk) (sub_ne_zero.mpr yk)).mpr e
  have nd : ¬5 ∣ s.val := fun h => sn ((ZMod.natCast_zmod_val s).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have small := G.le
  by_contra xy
  apply ht.2 (G.idx i k) (G.idx i x) (G.idx i y) ((G.inj i).ne xk.symm)
    ((G.inj i).ne yk.symm) ((G.inj i).ne xy) ⟨n,by omega⟩
    ⟨s.val,lt_of_lt_of_le (ZMod.val_lt s) (by decide : 5 ≤ 5^3)⟩ (Or.inl nd)
  · exact G.hit _ _ _ s (div_mul_cancel₀ _ (sub_ne_zero.mpr xk)).symm
  exact G.hit _ _ _ s (by rw [sy,div_mul_cancel₀ _ (sub_ne_zero.mpr yk)])

#print axioms clean
end Band
end Torus.Five.Profile
