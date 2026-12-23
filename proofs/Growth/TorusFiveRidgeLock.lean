import TorusFiveRidgeLink
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable {F:Board q a b t} {i j k:Fin t}
def Board.Both (F:Board q a b t) (i:Fin t) := ∀ x,F.Solid (i,x)

open Fair (dig switch digitEq advance twin)
variable [Fact q.Prime]

theorem lock (odd:2<q) (xy:x≠y) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (hi:F.Both i) (hj:F.Both j) (hk:F.Both k) (eq:F.e (i,x)=F.e (k,y))
    (s:F.S (i,x,u)=F.S (j,x,v))
    (hs:F.Sync {i,j,k} d) (lt:d<a) : F.Sync {i,j,k} (d+1) := by
  let T : Finset (Fin t) := {i,j,k}
  have big : 3≤T.card := by simp [T,ij,ik,jk]
  have mi : i∈T := by simp [T]
  have mj : j∈T := by simp [T]
  have mk : k∈T := by simp [T]
  have A := far odd xy ij (hi x) (hj x) (hi y) s
  have B := far odd xy (Ne.symm ij) (hj x) (hi x) (hj y) s.symm
  have link := hs.link odd big lt xy ik mi mk (hi x) (hi y) (hk x) (hk y) eq
  have pair : F.bit d i u = F.bit d j v := by
    have H := digitEq (by decide:0<2) lt ((ZMod.intCast_eq_intCast_iff _ _ _).mp s)
    rwa [hs.matching big lt (i,x,u) mi,hs.matching big lt (j,x,v) mj] at H
  have J : ∀ w,F.bit d j v=F.bit d j w := by
    by_cases c:x-F.bit d j v=x-F.bit d i v
    · exact hs.follow big lt xy ij.symm mj mi (hj x) (hi x) (hj y) B c
    have f : x-F.bit d j v=y-F.bit d k v := by
      by_contra g
      have l := (switch x y _ _ xy).mp g
      exact c (by rw [l,link])
    exact hs.follow big lt xy jk mj mk (hj x) (hk y) (hj y) (B.other eq) f
  have E : x-F.bit d i u=x-F.bit d j u := by rw [pair,J u]
  have I := hs.follow big lt xy ij mi mj (hi x) (hj x) (hi y) A E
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

theorem exclusive (odd:2<q) (xy:x≠y) (hi:F.Both i) (hj:F.Both j) (hk:F.Both k)
    (eq:F.e (i,x)=F.e (k,y)) (s:F.S (i,x,u)=F.S (j,x,v)) : i=j := by
  by_contra ij
  have A := far odd xy ij (hi x) (hj x) (hi y) s
  have B := far odd xy (Ne.symm ij) (hj x) (hi x) (hj y) s.symm
  have ik : i≠k := by
    rintro rfl
    exact A.apart eq.symm
  have jk : j≠k := by
    rintro rfl
    obtain ⟨d,l,c,g⟩ := B.other eq
    exact g c
  have sync (d:ℕ) (h:d≤a) : F.Sync {i,j,k} d := by
    induction d with
    | zero => intro l _ r _; simp [Int.ModEq]
    | succ d ih =>
      exact lock odd xy ij ik jk hi hj hk eq s (ih (by omega)) h
  have e : F.S (i,x,0)=F.S (j,x,0) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      (sync a le_rfl (i,x,0) (by simp) (j,x,0) (by simp))
  exact (F.ok (i,x,0) (j,x,0) (i,y,0) (by simp [ij]) (by simp [xy]) (by simp [Ne.symm ij])
    (twin e) (A.line (hi x) (hj x) (hi y) 0 0)).2.1 rfl

#print axioms exclusive
end Torus.Duplex.Ridge
