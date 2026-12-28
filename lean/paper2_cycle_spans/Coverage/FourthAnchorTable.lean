import Coverage.FourthAnchorSieve
namespace Coverage.CoprimeAttack.Fourth
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem anchor_table :
    anchorSieve 301994 190537 38 158160 18 27 41666666665 0 = true := by
  decide +kernel
end Coverage.CoprimeAttack.Fourth

