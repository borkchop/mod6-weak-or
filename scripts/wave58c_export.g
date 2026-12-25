# Wave 58C Atlas exporter. Writes one JSON object per line and flushes.

LoadPackage("atlasrep");;

if not IsBound(WAVE58C_OUT) then
  WAVE58C_OUT := "/tmp/wave58c_atlas.jsonl";
fi;

ToIntMatFF := function(mat)
  return List(mat, row -> List(row, x -> IntFFE(x)));
end;;

CharOfGens := function(gens)
  local F;
  F := FieldOfMatrixGroup(Group(gens));
  if F = Rationals or F = Integers then
    return 0;
  fi;
  return Characteristic(F);
end;;

CanReduce := function(gens, p)
  local c;
  c := CharOfGens(gens);
  return c = 0 or c = p;
end;;

ReduceGens := function(gens, p)
  local c;
  c := CharOfGens(gens);
  if c = 0 then
    return List(gens, m -> List(m, row -> List(row, x -> x mod p)));
  fi;
  return List(gens, ToIntMatFF);
end;;

AppendJsonMat := function(stream, mat)
  local i, j;
  AppendTo(stream, "[");
  for i in [1..Length(mat)] do
    if i > 1 then AppendTo(stream, ","); fi;
    AppendTo(stream, "[");
    for j in [1..Length(mat[i])] do
      if j > 1 then AppendTo(stream, ","); fi;
      AppendTo(stream, mat[i][j]);
    od;
    AppendTo(stream, "]");
  od;
  AppendTo(stream, "]");
end;;

ExportPair := function(stream, label, name, idx2, idx3, p2, p3)
  local g, a2, a3, gens2, gens3, n2, n3, genMats2, genMats3, i;
  g := AtlasGroup(name);
  if g = fail then
    Print("SKIP missing ", name, "\n");
    return;
  fi;
  a2 := AtlasGenerators(name, idx2);
  a3 := AtlasGenerators(name, idx3);
  if a2 = fail or a3 = fail then
    Print("SKIP missing rep ", label, "\n");
    return;
  fi;
  gens2 := a2.generators;
  gens3 := a3.generators;
  if not CanReduce(gens2, p2) or not CanReduce(gens3, p3) then
    Print("SKIP characteristic ", label, "\n");
    return;
  fi;
  n2 := DimensionsMat(gens2[1])[1];
  n3 := DimensionsMat(gens3[1])[1];
  genMats2 := ReduceGens(gens2, p2);
  genMats3 := ReduceGens(gens3, p3);

  AppendTo(stream, "{\"label\":\"", label, "\",\"atlas\":\"", name,
          "\",\"order\":", Size(g),
          ",\"idx2\":", idx2, ",\"idx3\":", idx3,
          ",\"n2\":", n2, ",\"n3\":", n3,
          ",\"p2\":", p2, ",\"p3\":", p3,
          ",\"gens2\":[");
  for i in [1..Length(genMats2)] do
    if i > 1 then AppendTo(stream, ","); fi;
    AppendJsonMat(stream, genMats2[i]);
  od;
  AppendTo(stream, "],\"gens3\":[");
  for i in [1..Length(genMats3)] do
    if i > 1 then AppendTo(stream, ","); fi;
    AppendJsonMat(stream, genMats3[i]);
  od;
  AppendTo(stream, "]}\n");
  Print("OK ", label, " order=", Size(g), " n=", n2, "x", n3, "\n");
end;;

stream := OutputTextFile(WAVE58C_OUT, false);;
SetPrintFormattingStatus(stream, false);

ExportPair(stream, "L3(2)_3x7", "L3(2)", 15, 20, 2, 3);
ExportPair(stream, "L3(2)_8x6", "L3(2)", 17, 18, 2, 3);
ExportPair(stream, "L3(2)_8x7", "L3(2)", 17, 20, 2, 3);
ExportPair(stream, "L2(8)_6x7", "L2(8)", 4, 7, 2, 3);
ExportPair(stream, "L2(8)_8x7", "L2(8)", 5, 7, 2, 3);
ExportPair(stream, "L2(11)_10x5", "L2(11)", 5, 8, 2, 3);
ExportPair(stream, "L2(11)_10x10", "L2(11)", 5, 10, 2, 3);
ExportPair(stream, "L2(13)_14x13", "L2(13)", 2, 3, 2, 3);
ExportPair(stream, "A6_4x4", "A6", 6, 9, 2, 3);
ExportPair(stream, "A6_4x6", "A6", 6, 10, 2, 3);
ExportPair(stream, "A6_4x9", "A6", 6, 11, 2, 3);
ExportPair(stream, "A7_4x6", "A7", 2, 7, 2, 3);
ExportPair(stream, "A7_6x6", "A7", 4, 7, 2, 3);
ExportPair(stream, "A7_6x13", "A7", 4, 8, 2, 3);
ExportPair(stream, "M11_10x5", "M11", 9, 12, 2, 3);
ExportPair(stream, "M11_10x10", "M11", 9, 14, 2, 3);
ExportPair(stream, "U3(3)_6x7", "U3(3)", 5, 9, 2, 3);
ExportPair(stream, "L3(3)_12x7", "L3(3)", 5, 11, 2, 3);
ExportPair(stream, "L3(3)_12x6", "L3(3)", 5, 9, 2, 3);
ExportPair(stream, "L3(3)_12x15", "L3(3)", 5, 12, 2, 3);
ExportPair(stream, "A8_4x7", "A8", 4, 11, 2, 3);
ExportPair(stream, "A8_6x7", "A8", 6, 11, 2, 3);
ExportPair(stream, "A8_14x14", "A8", 7, 12, 2, 3);
ExportPair(stream, "L2(16)_16x16", "L2(16)", 11, 2, 2, 3);
ExportPair(stream, "L2(17)_8x16", "L2(17)", 2, 6, 2, 3);
ExportPair(stream, "L2(17)_16x16", "L2(17)", 4, 6, 2, 3);
ExportPair(stream, "L2(19)_20x19", "L2(19)", 6, 7, 2, 3);
ExportPair(stream, "L2(23)_11x22", "L2(23)", 2, 5, 2, 3);
ExportPair(stream, "L2(23)_22x22", "L2(23)", 4, 5, 2, 3);
ExportPair(stream, "L2(27)_27x27", "L2(27)", 9, 2, 2, 3);
ExportPair(stream, "A9_8x7", "A9", 9, 18, 2, 3);
ExportPair(stream, "A9_8x21", "A9", 9, 19, 2, 3);
ExportPair(stream, "M12_10x10", "M12", 15, 18, 2, 3);
ExportPair(stream, "M12_10x15", "M12", 15, 19, 2, 3);
ExportPair(stream, "3A6_6x6", "3.A6", 5, 5, 2, 2);
ExportPair(stream, "2A6_4x4", "2.A6", 5, 5, 3, 3);
ExportPair(stream, "2A7_8x8", "2.A7", 2, 2, 3, 3);
ExportPair(stream, "S4(3)_5x10", "S4(3)", 6, 7, 3, 3);
ExportPair(stream, "J1_20x20", "J1", 8, 8, 2, 2);

CloseStream(stream);
QUIT;
