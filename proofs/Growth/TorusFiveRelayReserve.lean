import TorusFiveRelayDoor
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open Fair (dig switch digitEq advance twin)

omit [Fact q.Prime] in
theorem Board.Sync.pull (hs:F.Sync T d) (big:3≤T.card) (lt:d<a)
    {z:ZMod 2} (xy:x≠y) (ij:i≠j) (hi:i∈T) (hj:j∈T)
    (out:F.Outward (i,x) (j,z) (i,y)) (same:x-F.bit d i u = z-F.bit d j u) :
    ∀ w,F.bit d i u = F.bit d i w := by
  intro w
  apply (switch x y _ _ xy).mp
  intro e
  have L := hs.section big lt (i,x,u) (j,z,u) (i,y,w) hi hj hi same e
  exact (F.ok _ _ _ (by simp [ij]) (by simp [xy]) (by simp [Ne.symm ij]) L
    (out u w)).2.1 rfl

theorem Board.stabilize (odd:2<q) (xy:x≠y) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (hi:F.Solid (i,x)) (hk:F.Solid (k,y)) (eq:F.e (i,x)=F.e (k,y))
    (s:F.S (i,x,u)=F.S (j,x,v))
    (hs:F.Sync {i,j,k} d) (lt:d<a) : F.Sync {i,j,k} (d+1) := by
  let T : Finset (Fin t) := {i,j,k}
  have big : 3≤T.card := by simp [T,ij,ik,jk]
  have mi : i∈T := by simp [T]
  have mj : j∈T := by simp [T]
  have mk : k∈T := by simp [T]
  obtain ⟨_,_,A,B,C⟩:=F.protect odd xy ij hi hk eq s
  have link (w:ZMod q):F.bit d i w=F.bit d k w :=
    hs.align odd big lt xy mi mk ((hi w).trans (eq.trans (hk w).symm))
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
  have W (l:Ix q t) (h:l.1∈T) : dig 2 (2^d) (F.h l)=F.bit d i u := by
    rw [hs.matching big lt l h]
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with g|g|g
    · rw [g,←I]
    · rw [g,←J,pair]
    rw [g,←link,←I]
  intro l hl m hm
  rw [pow_succ]
  exact advance (hs l hl m hm) ((W l hl).trans (W m hm).symm)

theorem Board.reserve (F:Board q a b t) (odd:2<q) (xy:x≠y)
    (hi:F.Solid (i,x)) (hk:F.Solid (k,y)) (eq:F.e (i,x)=F.e (k,y))
    (s:F.S (i,x,u)=F.S (j,x,v)) : i=j := by
  by_contra ij
  obtain ⟨ik,jk,_,_,_⟩:=F.protect odd xy ij hi hk eq s
  have sync (d:ℕ) (h:d≤a) : F.Sync {i,j,k} d := by
    induction d with
    | zero => intro l _ r _; simp [Int.ModEq]
    | succ d ih =>
      exact Board.stabilize odd xy ij ik jk hi hk eq s (ih (by omega)) h
  exact ij (F.bin_inj xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (i,x,0) (by simp) (j,x,0) (by simp))))

#print axioms Board.reserve

end Torus.Duplex.Ridge
