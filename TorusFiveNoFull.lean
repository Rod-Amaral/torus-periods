import TorusFiveOneRay

/-! No row of any candidate table can be constant modulo 125. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

theorem no_complete (ht : Valid T) (all : ∀ k, (P.block x).val i k=h) : False := by
  let G := P.block x
  let f (j : K) := G.val j 0
  have fixed : ∀ j k, G.val j k=f j :=
    G.single_values ht all (fun j ne => P.isolated ht all ne)
  have inj : Function.Injective f := by
    intro j l e
    by_contra! ne
    exact P.isolated ht (fixed l) ne 0 e
  let v := index (x+1) 0 0
  obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp inj (P.A v)
  obtain ⟨_,_,p⟩ := P.finish ht (fixed j)
  exact P.private_row ht p v (by simp [v]) hj.symm

theorem different (ht : Valid T) (x h i : K) : ∃ k, (P.block x).val i k ≠ h := by
  by_contra! all
  exact P.no_complete ht all

theorem at_most_four (ht : Valid T) (x h i : K) : (P.block x).mass h i ≤ 4 := by
  obtain ⟨l,hl⟩ := P.different ht x h i
  have sub : fiber ((P.block x).val i) h ⊂ (univ : Finset K) :=
    ⟨subset_univ _,fun e => hl (mem_filter.mp (e (mem_univ l))).2⟩
  have lt := card_lt_card sub
  rw [card_univ,ZMod.card] at lt
  unfold Band.mass
  omega

theorem crowded (ht : Valid T) (x : K) :
    Density.crowded (fun i z => (P.block x).mass z i) :=
  Density.force ((P.block x).clean ht)
    (fun s sn z => (P.block x).counts ht s z (Or.inl sn))
    (fun i z => P.different ht x z i) ((P.block x).repeated ht)

#print axioms crowded
end Torus.Five.Profile.Sheet

namespace Torus.Five.Profile
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem row_varies125 (ht : Valid T) (x i : K) (a : ℤ) :
    ∃ k, ¬ ((T (index x i k)).val:ℤ) ≡ a [ZMOD 125] := by
  obtain ⟨P⟩ := Sheet.exists_sheet ht
  by_contra! h
  apply P.no_complete ht (x:=x) (i:=i) (h:=P.A (index x i 0))
  intro k
  have e := Int.modEq_iff_dvd.mp ((h k).trans (h 0).symm)
  rw [P.code,P.code] at e
  change (P.Z (index x i k):K)=(P.Z (index x i 0):K)
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  norm_num
  omega

#print axioms row_varies125
end Torus.Five.Profile
