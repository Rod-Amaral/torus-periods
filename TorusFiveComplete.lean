import TorusFiveExclusive

/-! A row with constant third digit has fixed fourth and fifth digits
    and must spend all the terminal directions within the row. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

theorem full_uniform (ht : Valid T) (all : ∀ k, G.val i k=c)
    (diff : ∃ j k, G.val j k ≠ c) : ∃ b, G.Uniform c i b := by
  obtain ⟨j,l,e⟩ := diff
  have ji : j ≠ i := by rintro rfl;exact e (all l)
  let s := (G.val j l-c)/(j-i)
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr ji)
  have insideR (k : K) : k ∈ fiber (G.val i) c := mem_filter.mpr ⟨mem_univ _,all k⟩
  have size : (fiber (G.val i) c).card=5 := by
    rw [eq_univ_of_forall insideR,card_univ,ZMod.card]
  have out (k : K) : Outside T (G.idx i k) 1 s := by
    apply G.another (l:=l) ji
    rw [all]
    unfold s
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)]
    ring
  have p := (G.slice i c).partial_graph ht (E:={s}) (by simp [sn.symm]) (by
    intro k _ u h
    rw [mem_singleton.mp h]
    exact out k)
  exact ⟨_,fun k _ => p.fixed (by rw [size,card_singleton]) k (insideR k) 0 (insideR 0)⟩

structure Complete (c b z i : K) : Prop where
  all : ∀ k, G.val i k=c
  fourth : G.Uniform c i b
  fifth : G.Fifth c b i z

theorem complete (ht : Valid T) (all : ∀ k, G.val i k=c)
    (diff : ∃ j k, G.val j k ≠ c) (seen : (G.slants c).Nonempty) :
    ∃ b z, G.Complete c b z i := by
  obtain ⟨b,hb⟩ := G.full_uniform ht all diff
  have size : G.mass c i=5 := by
    have e : fiber (G.val i) c=univ := eq_univ_of_forall (fun k => mem_filter.mpr ⟨mem_univ _,all k⟩)
    rw [mass,e,card_univ,ZMod.card]
  have nz := card_pos.mpr seen
  obtain ⟨z,hz⟩ := G.fifth_at ht hb (by omega) (by omega)
  exact ⟨b,z,all,hb,hz⟩

variable {G : Band T 0}

theorem Complete.eq (p : G.Complete c b z i) (k : K) :
    G.Z i k=rep c+5*(rep b+5*G.nextTail c b i k) := by
  rw [G.suffix (p.all k),G.suffix2 p.fourth (p.all k)]

theorem Complete.reject (p : G.Complete c b z i) (ht : Valid T)
    (out : ∀ k, Outside T (G.idx i k) 3 s) : False := by
  let R : Terminal T := {
    idx := G.idx i
    W := fun k => dropDigit (G.nextTail c b i k) z
    dx := G.horiz i
    dy := fun k l => by
      rw [G.vert,p.eq k,p.eq l]
      linear_combination 625*Torus.Five.digits (p.fifth l (p.all l)) -
        625*Torus.Five.digits (p.fifth k (p.all k))
  }
  exact R.no_outside ht out

#print axioms complete
#print axioms Complete.reject
end Torus.Five.Profile.Band
