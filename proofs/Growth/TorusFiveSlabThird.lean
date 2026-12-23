import TorusFiveSlabAvoid
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

open Fair (digitEq)
theorem Board.sync2 (xy:x≠y)
    (Q:F.Inside i x P) (L:¬F.Moves i x b) (R:F.SwitchRow k x y P)
    (s:F.S (i,x,u)=F.S (j,x,v)) (out:F.rootAt x j v≠P)
    (hs:F.Sync {i,j,k} d) (lt:d<a) : F.Sync {i,j,k} (d+1):=by
  obtain ⟨ij,ik,jk,D,A,B,C⟩:=Board.outward2 xy Q L R s out
  let T : Finset (Fin t) := {i,j,k}
  have big : 3≤T.card := by simp [T,ij,ik,jk]
  have mi : i∈T := by simp [T]
  have mj : j∈T := by simp [T]
  have mk : k∈T := by simp [T]
  have link:=hs.tie2 big lt mi mk ik xy Q D L R
  have pair : F.bit d i u = F.bit d j v := by
    have H := digitEq (by decide:0<2) lt ((ZMod.intCast_eq_intCast_iff _ _ _).mp s)
    rwa [hs.matching big lt (i,x,u) mi,hs.matching big lt (j,x,v) mj] at H
  have J : ∀ w,F.bit d j v=F.bit d j w := by
    by_cases c:x-F.bit d j v=x-F.bit d i v
    · exact hs.pull big lt xy ij.symm mj mi B c
    have f : x-F.bit d j v=y-F.bit d k v := by
      by_contra g
      have l := (switch x y _ _ xy).mp g
      exact c (by rw [l,link])
    exact hs.pull big lt xy jk mj mk C f
  have E : x-F.bit d i u=x-F.bit d j u := by rw [pair,J u]
  have I := hs.pull big lt xy ij mi mj A E
  have W (l:Ix 3 t) (h:l.1∈T) : dig 2 (2^d) (F.h l)=F.bit d i u := by
    rw [hs.matching big lt l h]
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with g|g|g
    · rw [g,←I]
    · rw [g,←J,pair]
    rw [g,←link,←I]
  intro l hl m hm
  rw [pow_succ]
  exact advance (hs l hl m hm) ((W l hl).trans (W m hm).symm)


theorem Board.third_pool (xy:x≠y)
    (Q:F.Inside i x P) (L:¬F.Moves i x b) (R:F.SwitchRow k x y P) (u:ZMod 3):
    F.S (i,x,u)∈F.pool x P:=by
  refine mem_filter.mpr ⟨mem_univ _,⟨i,u,rfl⟩,?_⟩
  intro j v V
  by_contra Z
  have ij:i≠j:=fun e=>Z (e ▸ Q v)
  have sync (d:ℕ) (h:d≤a):F.Sync {i,j,k} d:=by
    induction d with
    | zero=>intro i _ j _;simp [Int.ModEq]
    | succ d ih=>exact Board.sync2 xy Q L R V.symm Z (ih (by omega)) h
  exact ij (F.bin_inj xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (i,x,0) (by simp) (j,x,0) (by simp))))

#print axioms Board.third_pool

end
end Torus.Duplex.Ridge
