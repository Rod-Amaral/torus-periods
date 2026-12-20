import TorusFiveMajority

/-! Exterior slopes at a fixed third digit and the mass in a cell. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

def Incline (c s : K) := s ≠ 0 ∧ ∃ (y : I) (v : ℤ),
  (y.val:K) ≠ G.t ∧ ((T y).val:ℤ)=G.a+25*(rep c+v) ∧ (v:K)=s*((y.val:K)-G.t)

noncomputable def slants (c : K) : Finset K := by
  classical
  exact univ.filter (G.Incline c)

theorem slant : s ∈ G.slants c ↔ G.Incline c s := by
  classical
  simp [slants]

theorem slant_nz (c : K) : 0 ∉ G.slants c := fun p => (G.slant.mp p).1 rfl

theorem slant_out (h : s ∈ G.slants c) (e : G.val i k=c) :
    Outside T (G.idx i k) 2 s := by
  obtain ⟨_,y,v,yt,hy,eq⟩ := G.slant.mp h
  let u := (y.val:ℤ)-(G.idx i k).val
  have E : (u:K)=(y.val:K)-G.t := by
    unfold u
    rw [G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [E];exact sub_ne_zero.mpr yt
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨w,hw⟩
    exact un (by rw [hw];simp [show (25:K) = 0 by decide])
  apply cover (d:=2) (j:=0) (v:=v-5*G.tail i c k) out (by simp [u]) _ un
  · rw [E]
    simpa [show (5:K) = 0 by decide] using eq
  rw [hy,G.code,G.suffix e]
  ring

def mass (c i : K) := (fiber (G.val i) c).card

def batch (c i : K) := (fiber (G.val i) c).image (G.idx i)

theorem batch_card (c i : K) : (G.batch c i).card = G.mass c i :=
  card_image_of_injective _ (G.inj i)

theorem batch_disjoint (ne : i ≠ j) (c : K) : Disjoint (G.batch c i) (G.batch c j) := by
  apply disjoint_left.mpr
  intro t u w
  obtain ⟨k,_,rfl⟩ := mem_image.mp u
  obtain ⟨l,_,e⟩ := mem_image.mp w
  exact G.disjoint ne e.symm

def Uniform (c i b : K) := ∀ k, G.val i k=c → (G.tail i c k:K)=b

theorem uniform_at (ht : Valid T) (w : ∀ u, ∃ r, G.val u r ≠ c)
    (rich : 3 ≤ G.mass c i) : ∃ b, G.Uniform c i b := by
  obtain ⟨r,hr⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) rich)
  exact ⟨_,fun k hk => G.tail_fixed ht w rich k hk r (mem_filter.mp hr).2⟩

#print axioms slant_out
#print axioms uniform_at
end Torus.Five.Profile.Band
