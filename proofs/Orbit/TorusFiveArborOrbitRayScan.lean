import TorusFiveArborOrbitRaySquare

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option P}

abbrev Focal (p:ℕ):=Option (ZMod p) × ZMod p

def offset (x:XY p) (s:Option P):P:= match s with
  | none => x.1
  | some t => x.2-t*x.1

def beam (x:XY p) (s:Option P):Focal p:=(s,offset x s)

def scan (S:Finset (XY p)) (L:Focal p):= S.filter fun x=>offset x L.1=L.2

def singles (S:Finset (XY p)):=univ.filter fun L=>(scan S L).card=1

theorem mem_scan {L:Focal p}:x∈scan S L ↔ x∈S ∧ offset x L.1=L.2:=mem_filter

theorem offset_eq {x y:XY p} {s:Option P} : offset x s=offset y s ↔ ev x s y=0:=by
  cases s with
  | none=> simp [offset,ev,sub_eq_zero]
  | some t=>
    rw [offset,offset,ev]
    constructor <;> intro H <;> linear_combination -H

theorem direct {x y:XY p} {s:Option P} (ne:y≠x) (h:offset x s=offset y s) : dir x y=s:=by
  rw [offset_eq] at h
  unfold dir
  cases s with
  | none=>
    simp [ev,sub_eq_zero] at h
    simp [h]
  | some t=>
    simp only [ev] at h
    have H:y.1-x.1≠0:=by
      intro hx
      rw [hx,mul_zero,sub_zero] at h
      exact ne (Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp h))
    simp only [H, ↓reduceIte]
    exact congrArg some <| (div_eq_iff H).mpr (sub_eq_zero.mp h)

theorem scan_single {S:Finset (XY p)} {x:XY p} {s:Option P} (hx:x∈S) :
    scan S (beam x s)={x} ↔ s∈free_rays x S:=by
  simp only [free_rays,mem_sdiff,mem_univ,true_and]
  constructor
  · intro h hm
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hm
    obtain ⟨ne,hy⟩:=mem_erase.mp hy
    have yb:y∈scan S (beam x (dir x y)):=
      mem_scan.mpr ⟨hy,(offset_eq.mpr (ev_van x y)).symm⟩
    rw [h,mem_singleton] at yb
    contradiction
  intro h
  ext y
  rw [mem_singleton,mem_scan]
  constructor
  · rintro ⟨hy,ee⟩
    by_contra ne
    exact h (mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,hy⟩,direct ne ee.symm⟩)
  · rintro rfl
    exact ⟨hx,rfl⟩

end
end Torus.OrbitRay
