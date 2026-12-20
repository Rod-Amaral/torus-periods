import TorusFiveCell
import TorusFiveNoPartner
import TorusFiveFreedom

/-! Two blocks with a common prefix of three output digits. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G H : Band T 1} {i j k l c : K}

structure Peer (G H : Band T 1) : Prop where
  diff : (H.t:K) ≠ G.t
  same : H.a=G.a

theorem Peer.swap (p : Peer G H) : Peer H G := ⟨p.diff.symm,p.same.symm⟩

def direction (G H : Band T 1) (c v : K) := (v-c)/((H.t:K)-G.t)

theorem Peer.out (p : Peer G H) (h : G.val i k=c) (j l : K) :
    Outside T (G.idx i k) 3 (G.direction H c (H.val j l)) := by
  let u := ((H.idx j l).val:ℤ)-(G.idx i k).val
  have e : (u:K) = (H.t:K)-G.t := by
    unfold u
    rw [H.loc,G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := e.symm ▸ sub_ne_zero.mpr p.diff
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨q,hq⟩
    exact un (by rw [hq];simp [show (25:K) = 0 by decide])
  apply cover (d:=3) (j:=0) (v:=H.Z j l-G.Z i k) out (by simp [u]) _ un
  · rw [e,Int.cast_sub,direction,div_mul_cancel₀ _ (sub_ne_zero.mpr p.diff)]
    unfold val at h ⊢
    rw [h]
  rw [G.code,H.code,p.same]
  ring

theorem Peer.no_full (p : Peer G H) (ht : Valid T) (c i : K) :
    ∃ k, G.val i k ≠ c := by
  by_contra! h
  obtain ⟨j,l,hl⟩ : ∃ j l, G.val j l ≠ c := by
    by_contra! q
    exact G.varies ht q
  have ji : j ≠ i := by rintro rfl;exact hl (h l)
  let s := (G.val j l-c)/(j-i)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hl) (sub_ne_zero.mpr ji)
  let S := fiber (G.val i) c
  have all (k : K) : k ∈ S := mem_filter.mpr ⟨mem_univ _,h k⟩
  have rich : S.card=5 := by rw [show S=univ by exact eq_univ_of_forall all,card_univ,ZMod.card]
  have out (k : K) (_ : k ∈ S) (v : K) (hv : v ∈ ({s}:Finset K)) :
      Outside T (G.idx i k) 2 v := by
    rw [mem_singleton.mp hv]
    apply G.another (l:=l) ji
    rw [h]
    unfold s
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
    ring
  have pg := (G.slice i c).partial_graph ht (E:={s}) (by simp [sn.symm]) out
  have equal (k : K) : (G.tail i c k:K) = G.tail i c 0 :=
    pg.fixed (by change 6 ≤ S.card+_;rw [rich,card_singleton]) k (all k) 0 (all 0)
  have dv (k : K) := five_dvd (G.tail i c k-G.tail i c 0) (by rw [Int.cast_sub,equal k,sub_self])
  choose W w using dv
  let R : Terminal T := {
    idx := G.idx i
    W := W
    dx := G.horiz i
    dy := fun k m => by
      rw [G.vert,G.suffix (h m),G.suffix (h k)]
      linear_combination 625*w m - 625*w k
  }
  exact R.no_outside ht (s:=G.direction H c (H.val 0 0)) (fun k => p.out (h k) 0 0)

#print axioms Peer.no_full
end Torus.Five.Profile.Band
