import TorusFiveArborOrbitRayHalo
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def block (a d:ℕ) (g:ℤ):Finset (ZMod (2^a)):=
  univ.filter (fun r=>(r.val:ℤ) ≡ g [ZMOD (2^d:ℕ)])

theorem in_block {g:ℤ}:r∈block a d g ↔ (r.val:ℤ) ≡ g [ZMOD (2^d:ℕ)]:=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem down (X:d≤a) (g:ℤ):((g:ZMod (2^a)).val:ℤ) ≡ g [ZMOD (2^d:ℕ)]:=by
  apply baseEq X
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem block_size (g:ℤ) (E:d≤a):2^(a-d)≤(block a d g).card:=by
  let f:ℕ→ZMod (2^a):=fun k=>((g+(2^d:ℕ)*k:ℤ):ZMod (2^a))
  rw [←card_range (2^(a-d))]
  apply card_le_card_of_injOn f
  · intro k _
    apply in_block.mpr
    apply (down E _).trans
    rw [Int.modEq_iff_dvd]
    exact ⟨-(k:ℤ),by ring⟩
  intro i I j J K
  have H:=Int.ModEq.add_left_cancel (Int.ModEq.refl g)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp K)
  rw [show (2^a:ℕ)=2^d*2^(a-d) by rw [←pow_add,Nat.add_sub_of_le E],Nat.cast_mul] at H
  have D:=Int.ModEq.mul_left_cancel' (by positivity) H
  exact (Int.natCast_modEq_iff.mp D).eq_of_lt_of_lt (mem_range.mp I) (mem_range.mp J)

end
end Torus.Duplex.Ridge.Halo
