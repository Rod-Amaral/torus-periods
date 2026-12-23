import TorusFiveBinaryTight
import TorusLinearPrime

/-! A multiset of field points meeting every non-horizontal line in zero or two points. -/
namespace Torus.Paired
open Finset Tall
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {ι : Type} {S : Finset ι} {X Y : ι → ZMod p}

def regular (S : Finset ι) (X Y : ι → ZMod p) :=
  ∀ i∈S, ∀ t : ZMod p, ∃! j, j∈S ∧ i≠j ∧ X j-X i=t*(Y j-Y i)

def mixed (S : Finset ι) (Y : ι → ZMod p) :=
  ∃ i∈S, ∃ j∈S, Y i≠Y j

theorem inject (r : regular S X Y) (m : mixed S Y) {i j : ι}
    (hi : i∈S) (hj : j∈S) (x : X i=X j) (y : Y i=Y j) : i=j := by
  by_contra ne
  obtain ⟨u,hu,v,hv,uv⟩ := m
  obtain ⟨w,hw,df⟩ : ∃ w∈S, Y w≠Y i := by
    by_cases e : Y u=Y i
    · exact ⟨v,hv,fun h => uv (e.trans h.symm)⟩
    exact ⟨u,hu,e⟩
  let t := (X w-X i)/(Y w-Y i)
  have f : X w-X i=t*(Y w-Y i) := (div_mul_cancel₀ _ (sub_ne_zero.mpr df)).symm
  have eq := (r i hi t).unique (y₁:=j) (y₂:=w)
    ⟨hj,ne,by rw [x,y,sub_self,sub_self,mul_zero]⟩ ⟨hw,fun e => df (congrArg Y e.symm),f⟩
  exact df ((congrArg Y eq.symm).trans y.symm)

theorem outside (r : regular S X Y) (m : mixed S Y) {i : ι} (hi : i∈S) :
    (S.filter fun j => Y j≠Y i).card = p := by
  let T := S.filter fun j => Y j≠Y i
  have hit {j} (hj : j∈T) : X j-X i=(X j-X i)/(Y j-Y i)*(Y j-Y i) :=
    (div_mul_cancel₀ _ (sub_ne_zero.mpr (mem_filter.mp hj).2)).symm
  refine Eq.trans ?_ (show (univ : Finset (ZMod p)).card=p by simp [ZMod.card])
  refine card_bij (fun j _ => (X j-X i)/(Y j-Y i)) (by simp) ?_ ?_
  · intro j hj l hl eq
    have e := hit hj
    rw [eq] at e
    have df {j} (h : j∈T) : i≠j := fun a => (mem_filter.mp h).2 (congrArg Y a.symm)
    exact (r i hi _).unique ⟨(mem_filter.mp hj).1,df hj,e⟩ ⟨(mem_filter.mp hl).1,df hl,hit hl⟩
  intro t _
  obtain ⟨j,⟨hj,ne,e⟩,_⟩ := r i hi t
  have dif : Y j≠Y i := by
    intro h
    rw [h,sub_self,mul_zero] at e
    exact ne (inject r m hi hj (sub_eq_zero.mp e).symm h.symm)
  exact ⟨j,mem_filter.mpr ⟨hj,dif⟩,(div_eq_iff (sub_ne_zero.mpr dif)).mpr e⟩

theorem size (r : regular S X Y) (m : mixed S Y) :
    S.card=2*p ∧ ∀ i∈S, (S.filter fun j => Y j=Y i).card=p := by
  have hp := Tree.prime p
  let d := S.card-p
  have fibre {i} (hi : i∈S) : (S.filter fun j => Y j=Y i).card + p = S.card := by
    exact (congrArg (fun n => (S.filter fun j => Y j=Y i).card + n)
      (outside r m hi).symm).trans (card_filter_add_card_filter_not _)
  have tot : S.card=(S.image Y).card*d := by
    have all : S.card=∑ y ∈ S.image Y, (S.filter fun j => Y j=y).card :=
      card_eq_sum_card_fiberwise (f:=Y) (fun i hi => mem_image_of_mem Y hi)
    refine all.trans ?_
    rw [←smul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (Nat.eq_sub_of_add_eq (fibre hi))
  obtain ⟨i,hi,_⟩ := m
  have f := fibre hi
  have dvd : d∣p := by
    have e : d+p=S.card := Nat.sub_add_cancel (by omega)
    apply (Nat.dvd_add_iff_right (dvd_refl d)).mpr
    rw [e,tot]
    exact dvd_mul_left _ _
  have card : (S.image Y).card≤p := by simpa [ZMod.card] using card_le_univ (S.image Y)
  have ans : d=p := by
    rcases (Nat.dvd_prime hp).mp dvd with one|eq
    · rw [one,mul_one] at tot
      unfold d at one
      omega
    exact eq
  unfold d at ans
  refine ⟨by omega,?_⟩
  intro j hj
  have := fibre hj
  omega

#print axioms size
end Torus.Paired
