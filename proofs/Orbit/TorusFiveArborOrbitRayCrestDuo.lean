import TorusFiveArborOrbitRayCrestFollow
namespace Torus.Duplex.Ridge.Crest
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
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


variable {m:Fin t}

theorem Pair.coalesce (S:Pair F x y P i j) (I:l∈rest F y P i j)
    (L:(k,v)∈targets F x y P i j l) (R:(m,w)∈targets F x y P i j l)
    (N:v≠w):{(i,v),(j,v)}⊆targets F x y P i j l:=by
  let D:=fun z=>z=v ∨ z=w
  let T:Finset (Fin t):={i,j,l}
  have joint (d:ℕ) (le:d≤level F y P i j l):
      ∀k∈T,∀z:ZMod 2,∀u,D u→F.h (k,z,u) ≡ F.h (l,y,0) [ZMOD (2^d:ℕ)]:=by
    induction d with
    | zero=>simp [Int.ModEq]
    | succ d ih=>
      have B:=ih (Nat.le_of_succ_le le)
      have H:Bond F T D d:=fun a A E b C G=>
        (B a.1 A _ _ E).trans (B b.1 C _ _ G).symm
      intro h M z u U
      rcases U with rfl|rfl
      · exact S.follow I H le (.inl rfl) (.inr rfl) N L M z
      exact S.follow I H le (.inr rfl) (.inl rfl) N.symm R M z
  have B:=joint _ (le_refl _)
  intro p h
  rcases mem_insert.mp h with rfl|h
  · exact target.mpr ⟨.inl rfl,(target.mp L).2.1,B i (by simp [T]) _ _ (.inl rfl)⟩
  rw [mem_singleton.mp h]
  exact target.mpr ⟨.inr rfl,(target.mp L).2.1,B j (by simp [T]) _ _ (.inl rfl)⟩

theorem Pair.duo (S:Pair F x y P i j) (I:l∈rest F y P i j)
    (C:(targets F x y P i j l).card=2):
    ∃v,targets F x y P i j l={(i,v),(j,v)}:=by
  obtain ⟨⟨k,v⟩,L⟩:=card_pos.mp (show 0<(targets F x y P i j l).card by omega)
  refine ⟨v,?_⟩
  have H:({(i,v),(j,v)}:Finset (Fin t×ZMod q)).card=2:=by simp [S.ne]
  by_cases Z:∃p∈targets F x y P i j l,v≠p.2
  · obtain ⟨⟨m,w⟩,R,N⟩:=Z
    exact (eq_of_subset_of_card_le (S.coalesce I L R N) (C.trans H.symm).le).symm
  push Not at Z
  refine eq_of_subset_of_card_le ?_ (H.trans C.symm).le
  rintro ⟨m,w⟩ M
  have W:v=w:=Z _ M
  simp [W,(target.mp M).1]

end
end Torus.Duplex.Ridge.Crest
