import TorusFiveSlabTie
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)

theorem Board.no_two (F:Board q a b t) (odd:2<q) (xy:x≠y) (ne:j≠k)
    (A:F.Here i x l P) (B:F.Away i y l P) (M:F.Moves i x l)
    (C:F.Here j y l P) (D:F.Away j x l P) (N:¬F.Moves j y l)
    (U:F.Here k y l P) (V:F.Away k x l P) (W:¬F.Moves k y l):False:=by
  have ij:i≠j:=fun e=>B 0 (e.symm ▸ C 0)
  have ik:i≠k:=fun e=>B 0 (e.symm ▸ U 0)
  let T:Finset (Fin t):={i,j,k}
  have big:3≤T.card:=by simp [T,ij,ik,ne]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hk:k∈T:=by simp [T]
  have sync (d:ℕ) (h:d≤a):F.Sync T d:=by
    induction d with
    | zero=>intro u _ v _;simp [Int.ModEq]
    | succ d ih=>
      have R:=ih (by omega)
      have I:=R.tie big h odd hi hj ij xy A B C D M N
      have J:=R.tie big h odd hi hk ik xy A B U V M W
      have K:=R.bridge big h odd hj hk ne xy.symm C D U ((I 0).symm.trans (J 0))
      have E (w:Ix q t) (hw:w.1∈T):dig 2 (2^d) (F.h w)=F.bit d j 0:=by
        rw [R.matching big h w hw, K w.2.2]
        simp only [T,mem_insert,mem_singleton] at hw
        rcases hw with e|e|e
        · rw [e,I]
        · rw [e]
        rw [e,←J,I]
      intro u hu v hv
      rw [pow_succ]
      exact advance (R u hu v hv) ((E _ hu).trans (E _ hv).symm)
  exact ne (F.bin_inj xy.symm 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (j,y,0) hj (k,y,0) hk)))

#print axioms Board.no_two

end Torus.Duplex.Ridge
