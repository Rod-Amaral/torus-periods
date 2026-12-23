import TorusFiveMixExamples
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {S X:Finset (XY p)} {x:XY p}

theorem three_ev (t:Option P) (a b c:XY p)
    (u:ev x t a=0) (v:ev x t b=0) (w:ev x t c=0) : det a b c=0 := by
  cases t with
  | none =>
    simp [ev,sub_eq_zero] at u v w
    simp [det,←u,←v,←w]
  | some t =>
    simp only [ev] at u v w
    unfold det
    linear_combination (b.1-a.1)*(w-u)-(c.1-a.1)*(v-u)

theorem ray_size (arc:Arc S) (x:XY p) (t:Option P) :
    (S.filter fun a => dir x a=t).card ≤ 2 := by
  let T := S.filter fun a => dir x a=t
  by_contra! h
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<T.card by unfold T;omega)
  obtain ⟨c,hc,v⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b}:Finset (XY p)).card<T.card by simp [T,ab];omega)
  simp only [mem_insert,mem_singleton,not_or] at v
  have E (a:XY p) (ha:a∈T) : ev x t a=0 := by
    rw [←(mem_filter.mp ha).2]
    exact ev_van x a
  exact arc _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 _ (mem_filter.mp hc).1 ab
    (Ne.symm v.1) (Ne.symm v.2) (three_ev t a b c (E a ha) (E b hb) (E c hc))

def free_rays (x:XY p) (X:Finset (XY p)) :=
  (univ:Finset (Option P)) \ (X.erase x).image (dir x)

theorem rays_card (h:Arc X) (hx:x∈X) :
    (free_rays x X).card+X.card=p+2 := by
  have inj : Set.InjOn (dir x) ↑(X.erase x) := by
    intro a ha b hb eq
    obtain ⟨na,ma⟩ := mem_erase.mp ha
    obtain ⟨nb,mb⟩ := mem_erase.mp hb
    by_contra ne
    apply h x hx a ma b mb na.symm nb.symm ne
    rw [det_ev,eq,ev_van,mul_zero]
  have v := card_sdiff_add_card_eq_card (subset_univ ((X.erase x).image (dir x)))
  rw [card_image_of_injOn inj,card_erase_of_mem hx,card_univ,Fintype.card_option,ZMod.card] at v
  have := card_pos.mpr ⟨_,hx⟩
  unfold free_rays
  omega

def exempt (S X:Finset (XY p)) (x:XY p) := S.filter fun a => dir x a∈free_rays x X

theorem few_exempt (a:Arc S) (b:Arc X) (hx:x∈X) :
    (exempt S X x).card ≤ 2*(p+2-X.card) := by
  have t := sum_card_fiberwise_eq_card_filter S (free_rays x X) (dir x)
  unfold exempt
  rw [←t]
  have h := rays_card b hx
  have g := sum_le_sum (s:=free_rays x X) (fun d _ => ray_size a x d)
  rw [sum_const,smul_eq_mul] at g
  omega

#print axioms few_exempt
#print axioms rays_card
end Torus.Near
