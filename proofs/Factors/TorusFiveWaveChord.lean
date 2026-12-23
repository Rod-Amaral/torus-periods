import TorusFiveWaveRows
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable (h:Board q p f) {i j k:I} {u c:ZMod q}
include h

theorem Board.chord (a:i∈booth f c u) (b:j∈booth f c u) (ne:i≠j)
    {L:Option P × P} (d:i∈ray f univ L) (e:j∈ray f univ L) :
    L∈solo p f u := by
  obtain ⟨ci,li⟩ := mem_booth.mp a
  obtain ⟨cj,lj⟩ := mem_booth.mp b
  refine mem_filter.mpr ⟨mem_univ _,⟨_,d⟩,?_⟩
  intro k hk
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra v
  obtain ⟨t,a⟩ := slope (i:=k) (j:=i) (f:=f) (by rwa [li])
  apply h.avoid (k:=k) ne (fun eq => v (eq ▸ li)) (fun eq => v (eq ▸ lj)) _ (aligned d e hk)
  exact through (by simp only [shear,cj,ci,li,lj]) a

theorem Board.two_chords (a:i∈booth f c u) (big:2<(booth f c u).card) :
    ∃ L∈solo p f u, ∃ M∈solo p f u,
      L.1≠M.1 ∧ i∈ray f univ L ∧ i∈ray f univ M := by
  have two : 1<((booth f c u).erase i).card := by rw [card_erase_of_mem a];omega
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp two
  obtain ⟨ji,b⟩ := mem_erase.mp hj
  obtain ⟨ki,d⟩ := mem_erase.mp hk
  obtain ⟨L,il,jl⟩ := meet (p:=p) (f:=f) (mem_univ i) (mem_univ j)
  obtain ⟨M,im,km⟩ := meet (p:=p) (f:=f) (mem_univ i) (mem_univ k)
  refine ⟨L,h.chord a b ji.symm il jl,M,h.chord a d ki.symm im km,?_,il,im⟩
  intro e
  have eq : L=M := Prod.ext e (by rw [←(mem_filter.mp im).2,←e,(mem_filter.mp il).2])
  apply h.avoid ji.symm ki.symm jk _
    (aligned il jl (show k ∈ ray f univ L by rw [eq];exact km))
  exact through ((mem_filter.mp (mem_filter.mp b).1).2.trans
    (mem_filter.mp (mem_filter.mp a).1).2.symm)
    ((mem_filter.mp (mem_filter.mp d).1).2.trans (mem_filter.mp (mem_filter.mp a).1).2.symm)

#print axioms Board.two_chords
end Torus.Bridge
